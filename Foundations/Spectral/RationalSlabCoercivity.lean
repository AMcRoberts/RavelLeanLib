import Foundations.Spectral.RationalGreedyBound

/-!
# A checked rational principal-slab coercivity certificate

A weighted Gram certificate at the rational midpoint and an exact
polynomial Lipschitz bound certify the entire rational interval. All data,
checks, and estimates use Q; there is no eigenvalue or root enumeration.
-/

namespace Foundations.Spectral.RationalLyapunov

open scoped Matrix BigOperators

def powerEvaluation {n : ℕ} (t : ℚ) (v : Fin n → ℚ) : ℚ :=
  ∑ i, v i * t^i.val

def powerGram (n : ℕ) (t : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => t^(i.val+j.val)

theorem energy_powerGram {n : ℕ} (t : ℚ) (v : Fin n → ℚ) :
    energy (powerGram n t) v = (powerEvaluation t v)^2 := by
  simp only [energy,Matrix.mulVec,dotProduct,powerGram,powerEvaluation,pow_two,
    Finset.mul_sum,Finset.sum_mul,pow_add]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem energy_add {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    energy (H+K) v = energy H v+energy K v := by
  simp [energy,Matrix.add_mulVec,dotProduct_add]

theorem energy_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (c : ℚ) (v : Fin n → ℚ) :
    energy (c • H) v = c*energy H v := by
  simp [energy,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

theorem energy_lower {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    -(formSize H)*squareNorm v ≤ energy H v := by
  have he := energy_upper (-H) v
  have hs : formSize (-H) = formSize H := by simp [formSize]
  have hn : energy (-H) v = -energy H v := by simp [energy,Matrix.neg_mulVec,dotProduct_neg]
  rw [hs,hn] at he
  linarith

def intervalRadius (l u : ℚ) : ℚ := 1+|l|+|u|

def powerLipschitzSum (n : ℕ) (R : ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, (i.val+j.val : ℚ)*R^(i.val+j.val-1)

theorem intervalRadius_bound (l u t : ℚ) (hl : l ≤ t) (hu : t ≤ u) :
    |t| ≤ intervalRadius l u := by
  rw [abs_le]
  unfold intervalRadius
  constructor <;> linarith [neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u]

theorem power_difference_bound (l u x y : ℚ)
    (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u) (k : ℕ) :
    |x^k-y^k| ≤ (u-l)*(k : ℚ)*(intervalRadius l u)^(k-1) := by
  have hb := abs_pow_sub_pow_le (a := x) (b := y) k
  have hd : |x-y| ≤ u-l := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hm : max |x| |y| ≤ intervalRadius l u :=
    max_le (intervalRadius_bound l u x hx.1 hx.2) (intervalRadius_bound l u y hy.1 hy.2)
  have hwidth : 0 ≤ u-l := by linarith [hx.1,hx.2]
  apply hb.trans
  gcongr <;> positivity

theorem powerGram_difference_size {n : ℕ} (l u x y tau : ℚ) (htau : 0 ≤ tau)
    (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u) :
    formSize (tau • (powerGram n x-powerGram n y)) ≤
      tau*(u-l)*powerLipschitzSum n (intervalRadius l u) := by
  have hterm : ∀ i j : Fin n,
      |(tau • (powerGram n x-powerGram n y)) i j| ≤
        tau*(u-l)*((i.val+j.val : ℚ)*(intervalRadius l u)^(i.val+j.val-1)) := by
    intro i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,powerGram,abs_mul,
      abs_of_nonneg htau]
    have he := mul_le_mul_of_nonneg_left
      (power_difference_bound l u x y hx hy (i.val+j.val)) htau
    push_cast at he
    simpa only [mul_assoc] using he
  unfold formSize powerLipschitzSum
  calc
    (∑ i, ∑ j, |(tau • (powerGram n x-powerGram n y)) i j|) ≤
        ∑ i : Fin n, ∑ j : Fin n,
          tau*(u-l)*((i.val+j.val : ℚ)*(intervalRadius l u)^(i.val+j.val-1)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum (fun j _ => hterm i j)
    _ = _ := by simp [Finset.mul_sum]

structure SlabCoercivityCertificate (n : ℕ) where
  lower : ℚ
  upper : ℚ
  tau : ℚ
  margin : ℚ
  factor : Matrix (Fin n) (Fin n) ℚ
  weights : Fin n → ℚ

def SlabCoercivityCertificate.midpoint {n : ℕ} (C : SlabCoercivityCertificate n) : ℚ :=
  (C.lower+C.upper)/2

def SlabCoercivityCertificate.centerWitness {n : ℕ} (C : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) : SteinCertificate n where
  form := H+C.tau • powerGram n C.midpoint
  factor := C.factor
  weights := C.weights
  margin := 2*C.margin

def SlabCoercivityCertificate.check {n : ℕ} (C : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  decide (C.lower ≤ C.upper ∧ 0 ≤ C.tau ∧ 0 < C.margin ∧
    (C.centerWitness H).check 0 = true ∧
    C.tau*(C.upper-C.lower)*powerLipschitzSum n (intervalRadius C.lower C.upper) ≤ C.margin)

/-- A finite exact check proves a uniform rational interval estimate. -/
theorem SlabCoercivityCertificate.coercivity {n : ℕ} (C : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) (hc : C.check H = true)
    (t : ℚ) (ht : C.lower ≤ t ∧ t ≤ C.upper) (v : Fin n → ℚ) :
    C.margin*squareNorm v ≤ energy H v+C.tau*(powerEvaluation t v)^2 := by
  have hv := of_decide_eq_true hc
  obtain ⟨hlu,htau,hm,hcenter,hwidth⟩ := hv
  have hmid : C.lower ≤ C.midpoint ∧ C.midpoint ≤ C.upper := by
    unfold midpoint
    constructor <;> linarith
  have hcen := (C.centerWitness H).energy_decrease 0 hcenter v
  have hz : energy (C.centerWitness H).form ((0 : Matrix (Fin n) (Fin n) ℚ).mulVec v) = 0 := by
    simp [energy,Matrix.zero_mulVec]
  rw [hz] at hcen
  change (2*C.margin)*squareNorm v ≤ energy (H+C.tau • powerGram n C.midpoint) v - 0 at hcen
  simp only [sub_zero] at hcen
  let F : Matrix (Fin n) (Fin n) ℚ := C.tau • (powerGram n t-powerGram n C.midpoint)
  have hs : formSize F ≤ C.margin :=
    (powerGram_difference_size C.lower C.upper t C.midpoint C.tau htau ht hmid).trans hwidth
  have hlo := energy_lower F v
  have hprod := mul_le_mul_of_nonneg_right hs (squareNorm_nonneg v)
  have heq : H+C.tau • powerGram n t = (H+C.tau • powerGram n C.midpoint)+F := by
    dsimp [F]
    simp only [smul_sub]
    abel
  have he : energy (H+C.tau • powerGram n t) v =
      energy (H+C.tau • powerGram n C.midpoint) v+energy F v := by rw [heq,energy_add]
  rw [energy_add,energy_smul,energy_powerGram] at he
  linarith

/-- A rational witness to the principal slab, retained by the exact digit
certifier. Checking it is entirely rational and independent of the bridge. -/
def SlabCoercivityCertificate.slabCheck {n : ℕ} (C : SlabCoercivityCertificate n)
    (v : Fin n → ℤ) (t : ℚ) : Bool :=
  decide (C.lower ≤ t ∧ t ≤ C.upper ∧ |powerEvaluation t (fun i => (v i : ℚ))| ≤ 1)

theorem SlabCoercivityCertificate.slab_bound {n : ℕ} (C : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) (hc : C.check H = true)
    (v : Fin n → ℤ) (t : ℚ) (ht : C.slabCheck v t = true) :
    C.margin*squareNorm (fun i => (v i : ℚ)) ≤ energy H (fun i => (v i : ℚ))+C.tau := by
  obtain ⟨hl,hu,hval⟩ := of_decide_eq_true ht
  have he := C.coercivity H hc t ⟨hl,hu⟩ (fun i => (v i : ℚ))
  have htau := (of_decide_eq_true hc).2.1
  have hsq : (powerEvaluation t (fun i => (v i : ℚ)))^2 ≤ 1 := by
    nlinarith [sq_abs (powerEvaluation t (fun i => (v i : ℚ))),
      abs_nonneg (powerEvaluation t (fun i => (v i : ℚ)))]
  have hm := mul_le_mul_of_nonneg_left hsq htau
  linarith

/-- A finite window for exact lattice-region enumeration, proved from two
rational checks and per-state slab witnesses. This is not a carrier count. -/
theorem certified_orbit_enumeration_bound {n : ℕ} (C : SteinCertificate n)
    (S : SlabCoercivityCertificate n) (A : Matrix (Fin n) (Fin n) ℚ)
    (hc : C.check A = true) (hs : S.check C.form = true)
    (u : Fin n → ℚ) (D : ℚ) (hD : 0 ≤ D)
    (v : ℕ → Fin n → ℤ) (d t : ℕ → ℚ)
    (hd : ∀ k, |d k| ≤ D)
    (hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      A.mulVec (fun i => (v k i : ℚ))-d k • u)
    (hslab : ∀ k, S.slabCheck (v k) (t k) = true) :
    ∀ k i, |v k i| ≤
      (C.enumerationRadius A u (fun i => (v 0 i : ℚ)) D S.tau S.margin : ℤ) := by
  apply C.orbit_enumeration_bound A hc u D hD v d hd hstep S.tau S.margin
  · exact (of_decide_eq_true hs).2.2.1
  · intro k
    exact S.slab_bound C.form hs (v k) (t k) (hslab k)

/-- Exact checked fixture around the reciprocal-unit root. Its two-by-two
weighted Gram decomposition is rational LDL, not a square-root factor. -/
def reciprocalUnitSlab : SlabCoercivityCertificate 2 :=
  let m : ℚ := (2618/1000+2619/1000)/2
  let a : ℚ := 9/5
  let b : ℚ := m+1/3
  let c : ℚ := m^2-1/5
  { lower := 2618/1000
    upper := 2619/1000
    tau := 1
    margin := 1/10
    factor := !![1,b/a;0,1]
    weights := ![a,c-b^2/a] }

-- #eval reciprocalUnitSlab.check reciprocalUnitStein.form
-- #eval (reciprocalUnitSlab.slabCheck (![1,0] : Fin 2 → ℤ) (2618/1000),
--   reciprocalUnitSlab.slabCheck (![-2,1] : Fin 2 → ℤ) (2618/1000))
-- 
end Foundations.Spectral.RationalLyapunov
