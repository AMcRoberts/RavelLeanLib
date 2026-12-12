import Foundations.Spectral.RationalLyapunov

/-!
# Rational bounds for digit-driven Stein dynamics

The energy cap is computed from rational certificate data and a digit cap.
All estimates in this file are rational. The final coordinate bound also
needs a principal-slab coercivity certificate; this is made explicit, not
silently inferred from inertia or from an indefinite form.
-/

namespace Foundations.Spectral.RationalLyapunov

open scoped Matrix BigOperators

def squareNorm {n : ℕ} (v : Fin n → ℚ) : ℚ := ∑ i, (v i)^2

theorem squareNorm_nonneg {n : ℕ} (v : Fin n → ℚ) : 0 ≤ squareNorm v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg _)

theorem coordinate_sq_le_squareNorm {n : ℕ} (v : Fin n → ℚ) (i : Fin n) :
    (v i)^2 ≤ squareNorm v :=
  Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

def formSize {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) : ℚ :=
  ∑ i, ∑ j, |H i j|

theorem formSize_nonneg {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) : 0 ≤ formSize H :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))

theorem energy_upper {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    energy H v ≤ formSize H * squareNorm v := by
  have hpair : ∀ i j : Fin n, |v i * v j| ≤ squareNorm v := by
    intro i j
    have hi := coordinate_sq_le_squareNorm v i
    have hj := coordinate_sq_le_squareNorm v j
    have hs := sq_nonneg (|v i|-|v j|)
    rw [abs_mul]
    nlinarith [sq_abs (v i), sq_abs (v j)]
  have he : energy H v = ∑ i, ∑ j, H i j * (v i * v j) := by
    simp only [energy, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  calc
    (∑ i, ∑ j, H i j * (v i * v j)) ≤ ∑ i, ∑ j, |H i j| * squareNorm v := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      calc
        H i j * (v i * v j) ≤ |H i j * (v i * v j)| := le_abs_self _
        _ = |H i j| * |v i * v j| := abs_mul _ _
        _ ≤ |H i j| * squareNorm v := mul_le_mul_of_nonneg_left (hpair i j) (abs_nonneg _)
    _ = formSize H * squareNorm v := by simp [formSize, Finset.sum_mul]

theorem energy_sub_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ)
    (hsym : H.transpose = H) (x u : Fin n → ℚ) (d : ℚ) :
    energy H (x-d • u) = energy H x - 2*d*dotProduct u (H.mulVec x) + d^2*energy H u := by
  have hcross : dotProduct x (H.mulVec u) = dotProduct u (H.mulVec x) := by
    have he := Matrix.dotProduct_transpose_mulVec H u x
    rw [hsym] at he
    exact he.symm
  simp only [energy, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hcross]
  ring

/-- Young's inequality obtained from an explicit rational sum of squares;
no square root or embedding estimate is involved. -/
theorem cross_bound {n : ℕ} (r v : Fin n → ℚ) (d e : ℚ) (he : 0 < e) :
    -2*d*dotProduct r v ≤ (e/2)*squareNorm v + (2*d^2/e)*squareNorm r := by
  have hsq : 0 ≤ ∑ i, (e*v i+2*d*r i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hex : (∑ i, (e*v i+2*d*r i)^2) =
      e^2*squareNorm v + 4*e*d*dotProduct r v + 4*d^2*squareNorm r := by
    calc
      (∑ i, (e*v i+2*d*r i)^2) =
          ∑ i, (e^2*(v i)^2 + (4*e*d)*(r i*v i) + (4*d^2)*(r i)^2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [squareNorm,dotProduct,Finset.sum_add_distrib,Finset.mul_sum]
  rw [hex] at hsq
  refine le_of_mul_le_mul_right (a := e) ?_ he
  have hc : ((e/2)*squareNorm v+(2*d^2/e)*squareNorm r)*e =
      (e^2/2)*squareNorm v+2*d^2*squareNorm r := by
    field_simp
  rw [hc]
  nlinarith

def SteinCertificate.upperFactor {n : ℕ} (C : SteinCertificate n) : ℚ :=
  1 + C.margin + formSize C.form

def SteinCertificate.forcingRow {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) : Fin n → ℚ :=
  u ᵥ* (C.form*A)

def SteinCertificate.driftBudget {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) (D : ℚ) : ℚ :=
  D^2 * (2*squareNorm (C.forcingRow A u)/C.margin + |energy C.form u|)

def SteinCertificate.energyCap {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (u initial : Fin n → ℚ) (D : ℚ) : ℚ :=
  max (energy C.form initial) (2*C.upperFactor*C.driftBudget A u D/C.margin)

/-- Cap for the positive augmented energy H(v)+tau*l(v)^2. Using this
cap, rather than energyCap+tau, makes the WHOLE ellipsoid-slab invariant. -/
def SteinCertificate.augmentedCap {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (u initial : Fin n → ℚ) (D tau : ℚ) : ℚ :=
  max (energy C.form initial+tau)
    (2*C.upperFactor*(C.driftBudget A u D+tau)/C.margin)

theorem SteinCertificate.augmented_cap_rule {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hc : C.check A = true)
    (u initial : Fin n → ℚ) (D tau : ℚ) :
    0 ≤ 1-C.margin/(2*C.upperFactor) ∧
    energy C.form initial+tau ≤ C.augmentedCap A u initial D tau ∧
    (1-C.margin/(2*C.upperFactor))*C.augmentedCap A u initial D tau+
      C.driftBudget A u D+tau ≤ C.augmentedCap A u initial D tau := by
  have he : 0 < C.margin := (of_decide_eq_true hc).2.1
  have hs := formSize_nonneg C.form
  have hK : 0 < C.upperFactor := by unfold upperFactor;linarith
  have hnonneg : 0 ≤ 1-C.margin/(2*C.upperFactor) := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity : 0 < 2*C.upperFactor)).mpr
    unfold upperFactor
    linarith
  refine ⟨hnonneg,le_max_left _ _,?_⟩
  have hmax : 2*C.upperFactor*(C.driftBudget A u D+tau)/C.margin ≤ C.augmentedCap A u initial D tau :=
    le_max_right _ _
  have hr : 0 ≤ C.margin/(2*C.upperFactor) := by positivity
  have hm := mul_le_mul_of_nonneg_left hmax hr
  have hcancel : (C.margin/(2*C.upperFactor))*(2*C.upperFactor*(C.driftBudget A u D+tau)/C.margin) =
      C.driftBudget A u D+tau := by field_simp
  rw [hcancel] at hm
  nlinarith

theorem SteinCertificate.driven_drift {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true)
    (u v : Fin n → ℚ) (D d : ℚ) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    energy C.form (A.mulVec v-d • u) ≤
      energy C.form v - (C.margin/2)*squareNorm v + C.driftBudget A u D := by
  have hc := of_decide_eq_true hcheck
  have he : 0 < C.margin := hc.2.1
  have hs := C.energy_decrease A hcheck v
  change C.margin*squareNorm v ≤ energy C.form v-energy C.form (A.mulVec v) at hs
  have hy := cross_bound (C.forcingRow A u) v d C.margin he
  have hr : dotProduct u (C.form.mulVec (A.mulVec v)) = dotProduct (C.forcingRow A u) v := by
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rfl
  rw [energy_sub_smul C.form hc.1, hr]
  have hd2 : d^2 ≤ D^2 := by nlinarith [sq_abs d,abs_nonneg d]
  have hcoef : 0 ≤ 2*squareNorm (C.forcingRow A u)/C.margin + |energy C.form u| := by
    have := squareNorm_nonneg (C.forcingRow A u)
    positivity
  have hb := mul_le_mul_of_nonneg_right hd2 hcoef
  have hu : d^2*energy C.form u ≤ d^2*|energy C.form u| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg d)
  unfold driftBudget
  have hex : (2*d^2/C.margin)*squareNorm (C.forcingRow A u) =
      d^2*(2*squareNorm (C.forcingRow A u)/C.margin) := by ring
  rw [hex] at hy
  nlinarith

theorem SteinCertificate.driven_recurrence {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true)
    (u v : Fin n → ℚ) (D d : ℚ) (hD : 0 ≤ D) (hd : |d| ≤ D) :
    energy C.form (A.mulVec v-d • u) ≤
      (1-C.margin/(2*C.upperFactor))*energy C.form v + C.driftBudget A u D := by
  have hc := of_decide_eq_true hcheck
  have he : 0 < C.margin := hc.2.1
  have hK : 0 < C.upperFactor := by
    unfold upperFactor
    have := formSize_nonneg C.form
    linarith
  have hupper : energy C.form v ≤ C.upperFactor*squareNorm v := by
    have hu := energy_upper C.form v
    have hn := squareNorm_nonneg v
    unfold upperFactor
    nlinarith
  have hratio : 0 ≤ C.margin/(2*C.upperFactor) := by positivity
  have hx := mul_le_mul_of_nonneg_left hupper hratio
  have hcancel : (C.margin/(2*C.upperFactor))*(C.upperFactor*squareNorm v) =
      (C.margin/2)*squareNorm v := by field_simp
  rw [hcancel] at hx
  have hd' := C.driven_drift A hcheck u v D d hD hd
  nlinarith

/-- Uniform upper energy bound for every bounded-digit driven orbit.
The form is allowed to be indefinite. This is not yet a coordinate bound. -/
theorem SteinCertificate.orbit_energy_bound {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true)
    (u : Fin n → ℚ) (D : ℚ) (hD : 0 ≤ D)
    (v : ℕ → Fin n → ℚ) (d : ℕ → ℚ)
    (hd : ∀ k, |d k| ≤ D) (hstep : ∀ k, v (k+1) = A.mulVec (v k)-d k • u) :
    ∀ k, energy C.form (v k) ≤ C.energyCap A u (v 0) D := by
  have hc := of_decide_eq_true hcheck
  have he : 0 < C.margin := hc.2.1
  have hsize := formSize_nonneg C.form
  have hK : 0 < C.upperFactor := by unfold upperFactor; linarith
  have hremain : 0 ≤ 1-C.margin/(2*C.upperFactor) := by
    apply sub_nonneg.mpr
    apply (div_le_one (by positivity : 0 < 2*C.upperFactor)).mpr
    unfold upperFactor
    linarith
  have hcap : (C.margin/(2*C.upperFactor))*C.energyCap A u (v 0) D ≥ C.driftBudget A u D := by
    have hx : 2*C.upperFactor*C.driftBudget A u D/C.margin ≤ C.energyCap A u (v 0) D :=
      le_max_right _ _
    have hr : 0 ≤ C.margin/(2*C.upperFactor) := by positivity
    have hm := mul_le_mul_of_nonneg_left hx hr
    have hcancel : (C.margin/(2*C.upperFactor))*(2*C.upperFactor*C.driftBudget A u D/C.margin) =
        C.driftBudget A u D := by field_simp
    rwa [hcancel] at hm
  intro k
  induction k with
  | zero => exact le_max_left _ _
  | succ k ih =>
      rw [hstep]
      have hs := C.driven_recurrence A hcheck u (v k) D (d k) hD (hd k)
      have hm := mul_le_mul_of_nonneg_left ih hremain
      nlinarith

/-- Square-norm search bounds are only enumeration windows, never horizons. -/
def integerNormRadius (bound : ℚ) : ℕ := Nat.sqrt ⌈bound⌉₊

theorem integerNormRadius_bound {n : ℕ} (v : Fin n → ℤ) (bound : ℚ)
    (hbound : squareNorm (fun i => (v i : ℚ)) ≤ bound) :
    ∀ i, |v i| ≤ (integerNormRadius bound : ℤ) := by
  intro i
  have hi := coordinate_sq_le_squareNorm (fun i => (v i : ℚ)) i
  have hceil := Nat.le_ceil bound
  have hfinal : ((v i).natAbs : ℚ)^2 ≤ (⌈bound⌉₊ : ℚ) := by
    have ha : ((v i).natAbs : ℚ)^2 = (v i : ℚ)^2 := by
      have habs : ((v i).natAbs : ℚ) = |(v i : ℚ)| := by
        simpa only [Int.cast_abs] using (Nat.cast_natAbs (α := ℚ) (v i))
      rw [habs,sq_abs]
    rw [ha]
    linarith
  have hn : (v i).natAbs^2 ≤ ⌈bound⌉₊ := by exact_mod_cast hfinal
  have hr := Nat.le_sqrt'.mpr hn
  unfold integerNormRadius
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hr

/-- A finite enumeration window, NOT the orbit carrier or its horizon.
The carrier must be the exactly filtered lattice region. The natural square
root is computed with integer arithmetic. -/
def SteinCertificate.enumerationRadius {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (u initial : Fin n → ℚ) (D T eta : ℚ) : ℕ :=
  integerNormRadius ((C.energyCap A u initial D+T)/eta)

/-- The remaining coercivity obligation is explicit. It must come from a
checked principal-slab certificate, not from an assumption about `rel`.
Once supplied, this proves that the enumeration window cannot miss a point
of the certified orbit. It does NOT identify that window with the carrier. -/
theorem SteinCertificate.orbit_enumeration_bound {n : ℕ} (C : SteinCertificate n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hcheck : C.check A = true)
    (u : Fin n → ℚ) (D : ℚ) (hD : 0 ≤ D)
    (v : ℕ → Fin n → ℤ) (d : ℕ → ℚ)
    (hd : ∀ k, |d k| ≤ D)
    (hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      A.mulVec (fun i => (v k i : ℚ))-d k • u)
    (T eta : ℚ) (heta : 0 < eta)
    (hcoercive : ∀ k, eta*squareNorm (fun i => (v k i : ℚ)) ≤
      energy C.form (fun i => (v k i : ℚ))+T) :
    ∀ k i, |v k i| ≤ (C.enumerationRadius A u (fun i => (v 0 i : ℚ)) D T eta : ℤ) := by
  intro k i
  have he := C.orbit_energy_bound A hcheck u D hD
    (fun k i => (v k i : ℚ)) d hd hstep k
  have hsq : squareNorm (fun i => (v k i : ℚ)) ≤
      (C.energyCap A u (fun i => (v 0 i : ℚ)) D+T)/eta := by
    apply (le_div_iff₀ heta).mpr
    nlinarith [hcoercive k]
  exact integerNormRadius_bound (v k) _ hsq i

-- #eval (reciprocalUnitStein.energyCap reciprocalUnitCompanion ![1,0] ![1,0] 4,
--   reciprocalUnitStein.enumerationRadius reciprocalUnitCompanion ![1,0] ![1,0] 4 1 (1/10))
-- 
end Foundations.Spectral.RationalLyapunov
