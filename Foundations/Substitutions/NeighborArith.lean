import Foundations.Substitutions.GreedyStableEnergy
import Foundations.Spectral.PowerBasisStableProjection
import Foundations.Substitutions.GreedyScannerCorrect
import Foundations.Spectral.RationalBetaCompanion

/-!
# Exact arithmetic in `ℚ[β]` on power-basis coordinate vectors

Elements of `ℚ(β)` are rational coordinate vectors in the power basis `1, β, …, β^{n-1}`.
Multiplication by `β` is the certified companion matrix; the ring product is the finite sum of
its iterates.  Every real statement about `β` that the neighbor-graph certificate needs is
reduced to the sign of one such vector under the library's sign oracle.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov Foundations.RootIsolation
open scoped Matrix BigOperators

variable {rel : List ℤ}

/-- Coordinate vectors over `ℚ`. -/
abbrev QV (rel : List ℤ) : Type := Fin rel.length → ℚ

structure CoordinateData (n : ℕ) (α : Type) where
  values : Array α
  sized : values.size = n

def CoordinateData.down {n : ℕ} {α : Type} (d : CoordinateData n α) : Fin n → α :=
  fun i => d.values[i.val]'(by rw [d.sized]; exact i.isLt)

@[noinline] def coordinateData {n : ℕ} {α : Type} (x : Fin n → α) : CoordinateData n α :=
  ⟨Array.ofFn x, by simp⟩

@[simp] theorem coordinateData_down {n : ℕ} {α : Type} (x : Fin n → α) :
    (coordinateData x).down = x := by
  funext i
  simp [coordinateData, CoordinateData.down]

/-- Return array data rather than a function, so the compiler cannot eta-expand
the constructor and rebuild its array for every coordinate access. -/
@[noinline] def materializeQVBox (x : QV rel) : CoordinateData rel.length ℚ :=
  coordinateData x

@[simp] theorem materializeQVBox_eq (x : QV rel) : (materializeQVBox x).down = x := by
  simp [materializeQVBox]

def materializeQV (x : QV rel) : QV rel := (materializeQVBox x).down

@[simp] theorem materializeQV_eq (x : QV rel) : materializeQV x = x := by
  simp [materializeQV]

/-- Multiplication by `β`. -/
def mulβ (rel : List ℤ) (x : QV rel) : QV rel := (greedyBoundMatrix rel).mulVec x

/-- Box each iterate before taking the next step. Returning data rather than
a function prevents eta expansion from moving the cache into coordinate reads. -/
@[noinline] def betaPowerBox (rel : List ℤ) : ℕ → QV rel → CoordinateData rel.length ℚ
  | 0, x => materializeQVBox x
  | k+1, x =>
    let previous := betaPowerBox rel k x
    materializeQVBox (mulβ rel previous.down)

@[simp] theorem betaPowerBox_eq (rel : List ℤ) (k : ℕ) (x : QV rel) :
    (betaPowerBox rel k x).down = (mulβ rel)^[k] x := by
  induction k with
  | zero => simp [betaPowerBox]
  | succ k ih => simp [betaPowerBox, ih, Function.iterate_succ_apply']

def betaPower (rel : List ℤ) (k : ℕ) (x : QV rel) : QV rel := (betaPowerBox rel k x).down

@[simp] theorem betaPower_eq (rel : List ℤ) (k : ℕ) (x : QV rel) :
    betaPower rel k x = (mulβ rel)^[k] x := by simp [betaPower]

/-- The ring product. -/
@[noinline] def rmulBox (rel : List ℤ) (x y : QV rel) : CoordinateData rel.length ℚ :=
  let Y := materializeQVBox y
  let P := coordinateData fun j : Fin rel.length => betaPowerBox rel j.val x
  materializeQVBox (∑ j : Fin rel.length, Y.down j • (P.down j).down)

def rmul (rel : List ℤ) (x y : QV rel) : QV rel := (rmulBox rel x y).down

theorem rmul_eq (rel : List ℤ) (x y : QV rel) :
    rmul rel x y = ∑ j : Fin rel.length, y j • (mulβ rel)^[j.val] x := by
  simp [rmul, rmulBox, materializeQVBox_eq]

/-- The unit `1`. -/
def qone (rel : List ℤ) : QV rel := fun i => if i.val = 0 then 1 else 0

/-- Real evaluation at `β` of a rational coordinate vector. -/
noncomputable def qeval {rel : List ℤ} (β : ℝ) (x : QV rel) : ℝ :=
  ∑ i : Fin rel.length, (x i : ℝ) * β ^ (i : ℕ)

theorem qeval_add (β : ℝ) (x y : QV rel) : qeval β (x + y) = qeval β x + qeval β y := by
  simp [qeval, add_mul, Finset.sum_add_distrib]

theorem qeval_smul (β : ℝ) (c : ℚ) (x : QV rel) : qeval β (c • x) = (c : ℝ) * qeval β x := by
  simp [qeval, Finset.mul_sum, mul_assoc]

theorem qeval_neg (β : ℝ) (x : QV rel) : qeval β (-x) = -qeval β x := by
  simp [qeval, Finset.sum_neg_distrib]

theorem qeval_sub (β : ℝ) (x y : QV rel) : qeval β (x - y) = qeval β x - qeval β y := by
  simp [qeval, sub_mul, Finset.sum_sub_distrib]

theorem qeval_zero (β : ℝ) : qeval β (0 : QV rel) = 0 := by simp [qeval]

theorem qeval_sum {ι : Type*} (s : Finset ι) (β : ℝ) (f : ι → QV rel) :
    qeval β (∑ i ∈ s, f i) = ∑ i ∈ s, qeval β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qeval_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qeval_add, ih]

theorem qeval_qone (hpos : 0 < rel.length) (β : ℝ) : qeval β (qone rel) = 1 := by
  unfold qeval qone
  rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin rel.length)]
  · simp
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem qeval_eq_realEvaluation (β : ℝ) (x : QV rel) :
    qeval β x = realEvaluation β (fun i => (x i : ℝ)) := rfl

theorem qeval_mulβ (hpos : 0 < rel.length) (β : ℝ)
    (hroot : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    (x : QV rel) : qeval β (mulβ rel x) = β * qeval β x := by
  have hz : (β : ℂ) ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (β : ℂ) ^ (i : ℕ) := by
    exact_mod_cast hroot
  have h := companion_evaluation_eigen rel hpos (β : ℂ) hz (fun i => (x i : ℝ))
  rw [complexPowerEvaluation_real, complexPowerEvaluation_real] at h
  have hv : (fun i => ((mulβ rel x) i : ℝ)) =
      Matrix.mulVec (fun i j => (greedyBoundMatrix rel i j : ℝ)) (fun i => (x i : ℝ)) := by
    ext i
    simp [mulβ, Matrix.mulVec, dotProduct]
  rw [qeval_eq_realEvaluation, hv, qeval_eq_realEvaluation]
  exact_mod_cast h

theorem qeval_mulβ_iter (hpos : 0 < rel.length) (β : ℝ)
    (hroot : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    (k : ℕ) (x : QV rel) : qeval β ((mulβ rel)^[k] x) = β ^ k * qeval β x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, qeval_mulβ hpos β hroot, pow_succ]; ring

theorem qeval_rmul (hpos : 0 < rel.length) (β : ℝ)
    (hroot : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    (x y : QV rel) : qeval β (rmul rel x y) = qeval β x * qeval β y := by
  rw [rmul_eq, qeval_sum]
  simp only [qeval_smul, qeval_mulβ_iter hpos β hroot]
  unfold qeval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Coefficient vectors of `p/(X-β)`, by synthetic division, downward from the leading
coefficient: `rqNat k` is the coefficient of `X^{n-1-k}`. -/
@[noinline] def rqNatBox (rel : List ℤ) : ℕ → CoordinateData rel.length ℚ
  | 0 => materializeQVBox (qone rel)
  | k + 1 =>
    let previous := rqNatBox rel k
    materializeQVBox ((-(rel.getD (rel.length - 1 - k) 0 : ℚ)) • qone rel + mulβ rel previous.down)

def rqNat (rel : List ℤ) (k : ℕ) : QV rel := (rqNatBox rel k).down

theorem rqNat_zero (rel : List ℤ) : rqNat rel 0 = qone rel := by simp [rqNat, rqNatBox]

theorem rqNat_succ (rel : List ℤ) (k : ℕ) :
    rqNat rel (k + 1) = (-(rel.getD (rel.length - 1 - k) 0 : ℚ)) • qone rel + mulβ rel (rqNat rel k) := by
  simp [rqNat, rqNatBox]

/-- The `i`-th coordinate of the principal right eigenvector, as an element of `ℚ[β]`. -/
def rq (rel : List ℤ) (i : Fin rel.length) : QV rel := rqNat rel (rel.length - 1 - i.val)

theorem quotientRelationPolynomial_real_coeff (rel : List ℤ) (m : ℕ) :
    ((quotientRelationPolynomial rel).toRealPolynomial).coeff m =
      if m = rel.length then 1 else if m < rel.length then -(rel.getD m 0 : ℝ) else 0 := by
  unfold PolyQ.toRealPolynomial
  rw [Polynomial.coeff_map, quotientRelationPolynomial_eq]
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases hm : m = rel.length
  · subst hm
    have h0 : ∀ i : Fin rel.length, (rel.length = i.val) ↔ False := fun i => by
      constructor
      · intro h; exact absurd h (Nat.ne_of_gt i.isLt)
      · intro h; exact h.elim
    simp [h0]
  · by_cases hlt : m < rel.length
    · have hsum : (∑ i : Fin rel.length, (rel.getD i.val 0 : ℚ) * (if m = i.val then 1 else 0)) =
          (rel.getD m 0 : ℚ) := by
        rw [Finset.sum_eq_single (⟨m, hlt⟩ : Fin rel.length)]
        · simp
        · intro b _ hb
          have : m ≠ b.val := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      simp [hm, hlt]
    · have hsum : (∑ i : Fin rel.length, (rel.getD i.val 0 : ℚ) * (if m = i.val then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have : m ≠ i.val := fun h => hlt (h ▸ i.isLt)
        simp [this]
      rw [hsum]
      simp [hm, hlt]

theorem principalQuotient_coeff_rec (D : GreedyMethodDomain rel) (j : ℕ) :
    (principalQuotient D).coeff j - D.β * (principalQuotient D).coeff (j + 1) =
      ((quotientRelationPolynomial rel).toRealPolynomial).coeff (j + 1) := by
  have h : ((Polynomial.X - Polynomial.C D.β) * principalQuotient D).coeff (j + 1) =
      ((quotientRelationPolynomial rel).toRealPolynomial).coeff (j + 1) := by
    rw [principalQuotient_factor D]
  rw [mul_comm, Polynomial.coeff_mul_X_sub_C] at h
  rw [← h]; ring

theorem principalQuotient_coeff_top (D : GreedyMethodDomain rel) :
    (principalQuotient D).coeff (rel.length - 1) = 1 := by
  have h := principalQuotient_coeff_rec D (rel.length - 1)
  have hn := D.pos
  have h1 : rel.length - 1 + 1 = rel.length := by omega
  rw [h1, quotientRelationPolynomial_real_coeff, if_pos rfl] at h
  have h2 : (principalQuotient D).coeff rel.length = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by have := principalQuotient_degree D; omega)
  rw [h2] at h
  linarith

theorem qeval_rqNat (D : GreedyMethodDomain rel) :
    ∀ k, k + 1 ≤ rel.length →
      qeval D.β (rqNat rel k) = (principalQuotient D).coeff (rel.length - 1 - k) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [rqNat_zero, Nat.sub_zero]
    rw [qeval_qone D.pos, principalQuotient_coeff_top]
  | succ k ih =>
    intro hk
    have hn := D.pos
    have h := principalQuotient_coeff_rec D (rel.length - 1 - (k + 1))
    have h1 : rel.length - 1 - (k + 1) + 1 = rel.length - 1 - k := by omega
    rw [h1, quotientRelationPolynomial_real_coeff, if_neg (by omega), if_pos (by omega)] at h
    rw [rqNat_succ, qeval_add, qeval_smul, qeval_qone D.pos, qeval_mulβ D.pos D.β D.root, ih (by omega)]
    have : (principalQuotient D).coeff (rel.length - 1 - (k + 1)) =
        -(rel.getD (rel.length - 1 - k) 0 : ℝ) + D.β * (principalQuotient D).coeff (rel.length - 1 - k) := by
      linarith
    rw [this]
    push_cast
    ring

theorem qeval_rq (D : GreedyMethodDomain rel) (i : Fin rel.length) :
    qeval D.β (rq rel i) = principalRight D i := by
  unfold rq principalRight
  rw [qeval_rqNat D _ (by have := i.isLt; omega)]
  congr 1
  have := i.isLt
  omega

/-- The element `β^i`. -/
def qpow (rel : List ℤ) (i : Fin rel.length) : QV rel := Pi.single i 1

theorem qeval_qpow (β : ℝ) (i : Fin rel.length) : qeval β (qpow rel i) = β ^ (i : ℕ) := by
  unfold qeval qpow
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The derivative `p'(β)` as the element `Σ βⁱ rᵢ`. -/
@[noinline] def derivqBox (rel : List ℤ) : CoordinateData rel.length ℚ :=
  let R := coordinateData fun i : Fin rel.length => materializeQVBox (rq rel i)
  let P := coordinateData fun i : Fin rel.length => rmulBox rel (qpow rel i) (R.down i).down
  materializeQVBox (∑ i : Fin rel.length, (P.down i).down)

def derivq (rel : List ℤ) : QV rel := (derivqBox rel).down

theorem derivq_eq (rel : List ℤ) :
    derivq rel = ∑ i : Fin rel.length, rmul rel (qpow rel i) (rq rel i) := by
  simp [derivq, derivqBox, rmul]

theorem qeval_derivq (D : GreedyMethodDomain rel) :
    qeval D.β (derivq rel) = realEvaluation D.β (principalRight D) := by
  rw [derivq_eq, qeval_sum]
  simp only [qeval_rmul D.pos D.β D.root, qeval_qpow, qeval_rq]
  unfold realEvaluation
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The numerator vector `P d - ℓβ(d) r` of `P · γ(d)`, coordinatewise in `ℚ[β]`. -/
@[noinline] def gammaNumBox (rel : List ℤ) (d : QV rel) (i : Fin rel.length) :
    CoordinateData rel.length ℚ :=
  let Dq := derivqBox rel
  let A := rmulBox rel Dq.down (d i • qone rel)
  let B := rmulBox rel d (rq rel i)
  materializeQVBox fun k => A.down k - B.down k

def gammaNum (rel : List ℤ) (d : QV rel) (i : Fin rel.length) : QV rel := (gammaNumBox rel d i).down

theorem gammaNum_spec (rel : List ℤ) (d : QV rel) (i : Fin rel.length) :
    gammaNum rel d i = rmul rel (derivq rel) (d i • qone rel) - rmul rel d (rq rel i) := by
  funext k
  simp [gammaNum, gammaNumBox, derivq, rmul]

theorem qeval_gammaNum (D : GreedyMethodDomain rel) (d : QV rel) (i : Fin rel.length) :
    qeval D.β (gammaNum rel d i) =
      realEvaluation D.β (principalRight D) * (d i : ℝ) -
        qeval D.β d * principalRight D i := by
  rw [gammaNum_spec, qeval_sub, qeval_rmul D.pos D.β D.root, qeval_rmul D.pos D.β D.root, qeval_smul,
    qeval_qone D.pos, qeval_derivq, qeval_rq]
  ring

/-- The numerator `Σ Hᵢⱼ wᵢ wⱼ` of `P² · energy(γ d)` in `ℚ[β]`. -/
def energyNum (C : GreedyBoundCertificate rel) (d : QV rel) : QV rel :=
  ∑ i : Fin rel.length, ∑ j : Fin rel.length,
    C.stein.form i j • rmul rel (gammaNum rel d i) (gammaNum rel d j)

theorem qeval_energyNum (C : GreedyBoundCertificate rel) (D : GreedyMethodDomain rel)
    (d : QV rel) :
    qeval D.β (energyNum C d) =
      stableEnergy C (fun i => qeval D.β (gammaNum rel d i)) := by
  unfold energyNum stableEnergy realMatrixEnergy
  rw [qeval_sum]
  simp only [qeval_sum, qeval_smul, qeval_rmul D.pos D.β D.root]
  simp only [Matrix.mulVec, dotProduct, rationalMatrixReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gammaNum_eq_smul (D : GreedyMethodDomain rel) (hP : realEvaluation D.β (principalRight D) ≠ 0)
    (d : QV rel) :
    (fun i => qeval D.β (gammaNum rel d i)) =
      realEvaluation D.β (principalRight D) •
        powerBasisStableProjection D (fun i => (d i : ℝ)) := by
  ext i
  rw [qeval_gammaNum]
  simp only [powerBasisStableProjection, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  rw [qeval_eq_realEvaluation]
  field_simp

/-- **The exact energy of the stable projection:** `P² · ν(γ d)² = ℓβ(energyNum d)`. -/
theorem qeval_energyNum_eq (C : GreedyBoundCertificate rel) (D : GreedyMethodDomain rel)
    (hP : realEvaluation D.β (principalRight D) ≠ 0) (d : QV rel) :
    qeval D.β (energyNum C d) =
      realEvaluation D.β (principalRight D) ^ 2 *
        stableEnergy C (powerBasisStableProjection D (fun i => (d i : ℝ))) := by
  rw [qeval_energyNum, gammaNum_eq_smul D hP]
  unfold stableEnergy realMatrixEnergy
  simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, pow_two, mul_assoc]

/-! ### Deciding signs through the oracle -/

/-- A common positive denominator of the coordinates. -/
def denProd (x : QV rel) : ℕ := ∏ i, (x i).den

theorem denProd_pos (x : QV rel) : 0 < denProd x :=
  Finset.prod_pos fun i _ => (x i).den_pos

/-- Clear denominators coordinatewise. -/
def clearDen (x : QV rel) : Fin rel.length → ℤ :=
  fun i => (x i).num * ((denProd x / (x i).den : ℕ) : ℤ)

theorem clearDen_cast (x : QV rel) (i : Fin rel.length) :
    ((clearDen x i : ℤ) : ℚ) = (denProd x : ℚ) * x i := by
  have hd : (x i).den ∣ denProd x := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hd
  have hpos : 0 < (x i).den := (x i).den_pos
  have hdiv : denProd x / (x i).den = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hpos
  unfold clearDen
  rw [hdiv]
  push_cast
  rw [hk]
  push_cast
  have h2 : x i * ((x i).den : ℚ) = (x i).num := Rat.mul_den_eq_num (x i)
  linear_combination (k : ℚ) * h2.symm

theorem greedyRealEval_clearDen (β : ℝ) (x : QV rel) :
    greedyRealEval (clearDen x) β = (denProd x : ℝ) * qeval β x := by
  unfold greedyRealEval qeval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := clearDen_cast x i
  have h' : ((clearDen x i : ℤ) : ℝ) = (denProd x : ℝ) * (x i : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h
    simpa using this
  rw [h']; ring

/-- The sign of an exact element, decided by the oracle. -/
@[noinline] def cachedClearDenBox (x : QV rel) : CoordinateData rel.length ℤ :=
  let X := materializeQVBox x
  coordinateData (clearDen X.down)

@[simp] theorem cachedClearDenBox_eq (x : QV rel) : (cachedClearDenBox x).down = clearDen x := by
  simp [cachedClearDenBox, materializeQVBox_eq]

def cachedClearDen (x : QV rel) : Fin rel.length → ℤ := (cachedClearDenBox x).down

theorem cachedClearDen_eq (x : QV rel) : cachedClearDen x = clearDen x := by
  simp [cachedClearDen]

/-! ### One literal per vector
A vector passed to a sign oracle is packed into a single natural number (zigzag digits in base
`Σ digits + 1`) before the oracle reads it. Kernel `Nat` arithmetic is GMP-accelerated, so the
literal is computed once and cached under its term; every coordinate read is then `/`, `%`, `^`
on that literal instead of re-deriving the vector's closure chain. -/

/-- Zigzag `ℤ → ℕ`. -/
def zigZ (a : ℤ) : ℕ := if 0 ≤ a then 2 * a.toNat else 2 * (-a).toNat - 1

def unzigZ (k : ℕ) : ℤ := if k % 2 = 0 then ((k / 2 : ℕ) : ℤ) else -(((k + 1) / 2 : ℕ) : ℤ)

theorem unzigZ_zigZ (a : ℤ) : unzigZ (zigZ a) = a := by
  unfold zigZ unzigZ
  split_ifs with h1 h2 h2 <;> omega

/-- A whole integer vector as one natural-number literal: digits `zigZ vᵢ` in base `M`. -/
structure PackedZ (n : ℕ) where
  base : ℕ
  code : ℕ

def packZ {n : ℕ} (v : Fin n → ℤ) : PackedZ n :=
  let ds := List.ofFn fun i => zigZ (v i)
  ⟨ds.sum + 1, Nat.ofDigits (ds.sum + 1) ds⟩

def unpackZ {n : ℕ} (P : PackedZ n) : Fin n → ℤ :=
  fun i => unzigZ ((P.code / P.base ^ (i : ℕ)) % P.base)

theorem packZ_ofDigits_digit (M : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, x < M) (i : ℕ) :
    (Nat.ofDigits M L / M ^ i) % M = L.getD i 0 := by
  induction L generalizing i with
  | nil =>
    simp [Nat.ofDigits]
  | cons a L ih =>
    have ha : a < M := hL a (by simp)
    have hM : 0 < M := lteq_of_lt_of_le' ha
    rw [Nat.ofDigits_cons]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha,
        zero_add]
      simpa using ih (fun x hx => hL x (by simp [hx])) i
where
  lteq_of_lt_of_le' {a M : ℕ} (h : a < M) : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le a) h

theorem unpackZ_packZ {n : ℕ} (v : Fin n → ℤ) : unpackZ (packZ v) = v := by
  funext i
  simp only [unpackZ, packZ]
  set ds := List.ofFn fun i => zigZ (v i)
  have hlt : ∀ x ∈ ds, x < ds.sum + 1 := fun x hx =>
    Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  rw [packZ_ofDigits_digit _ ds hlt]
  have : ds.getD i 0 = zigZ (v i) := by
    simp [ds, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  rw [this, unzigZ_zigZ]

def qsign (O : SignOracle rel) (x : QV rel) : ℤ := O.sign (unpackZ (packZ (cachedClearDenBox x).down))

theorem qsign_nonneg_iff (O : SignOracle rel) (D : GreedyMethodDomain rel) (hO : O.Correct D)
    (x : QV rel) : 0 ≤ qsign O x ↔ 0 ≤ qeval D.β x := by
  unfold qsign
  rw [unpackZ_packZ, cachedClearDenBox_eq]
  rw [hO, greedyRealEval_clearDen]
  have : (0 : ℝ) < denProd x := by exact_mod_cast denProd_pos x
  constructor
  · intro h; exact (mul_nonneg_iff_of_pos_left this).1 h
  · intro h; exact mul_nonneg this.le h

/-- `0 ≤ x`. -/
def nonnegTest (O : SignOracle rel) (x : QV rel) : Bool := decide (0 ≤ qsign O x)

/-- `0 < x`. -/
def posTest (O : SignOracle rel) (x : QV rel) : Bool := !(decide (0 ≤ qsign O (-x)))

theorem nonnegTest_iff (O : SignOracle rel) (D : GreedyMethodDomain rel) (hO : O.Correct D)
    (x : QV rel) : nonnegTest O x = true ↔ 0 ≤ qeval D.β x := by
  unfold nonnegTest
  rw [decide_eq_true_iff, qsign_nonneg_iff O D hO]

theorem posTest_iff (O : SignOracle rel) (D : GreedyMethodDomain rel) (hO : O.Correct D)
    (x : QV rel) : posTest O x = true ↔ 0 < qeval D.β x := by
  unfold posTest
  rw [Bool.not_eq_true', decide_eq_false_iff_not, qsign_nonneg_iff O D hO, qeval_neg]
  constructor
  · intro h; linarith [not_le.1 h]
  · intro h; linarith

/-! ### Inverse of multiplication by `β` and the bridge to the exact power-basis ring -/

/-- Division by `β`, exact when the constant coefficient of the relation is nonzero. -/
def invβ (rel : List ℤ) (y : QV rel) : QV rel := fun j =>
  if j.val + 1 = rel.length then y ⟨0, Fin.pos j⟩ / (rel.getD 0 0 : ℚ)
  else if h : j.val + 1 < rel.length then
    y ⟨j.val + 1, h⟩ - (rel.getD (j.val + 1) 0 : ℚ) * (y ⟨0, Fin.pos j⟩ / (rel.getD 0 0 : ℚ))
  else 0

open Foundations.FiniteAdelicCarrier.Executable in
theorem mulβ_eq_rationalBetaMul (rel : List ℤ) (x : QV rel) :
    mulβ rel x = rationalBetaMul ⟨rel.length, rel.map Neg.neg⟩ x := by
  rw [rationalBetaMul_eq_ratAct]
  funext i
  simp [mulβ, Foundations.Spectral.BetaPrimary.ratAct, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, greedyBoundMatrix]

open Foundations.FiniteAdelicCarrier.Executable in
theorem mulβ_apply (rel : List ℤ) (x : QV rel) (i : Fin rel.length) :
    mulβ rel x i = (if h : i.val = 0 then 0 else x ⟨i.val - 1, by omega⟩) +
      (rel.getD i.val 0 : ℚ) * x ⟨rel.length - 1, by have := i.isLt; omega⟩ := by
  rw [mulβ_eq_rationalBetaMul]
  unfold rationalBetaMul
  have hi := i.isLt
  have hz : (zcoeff (rel.map Neg.neg) i.val : ℚ) = -(rel.getD i.val 0 : ℚ) := by
    unfold zcoeff
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp
  rw [hz]
  by_cases h0 : i.val = 0
  · simp [h0, qcoeff, show rel.length - 1 < rel.length by omega]
    ring
  · simp [h0, qcoeff, show rel.length - 1 < rel.length by omega, show i.val - 1 < rel.length by omega]
    ring

theorem invβ_last (rel : List ℤ) (y : QV rel) (hpos : 0 < rel.length) :
    invβ rel y ⟨rel.length - 1, by omega⟩ = y ⟨0, hpos⟩ / (rel.getD 0 0 : ℚ) := by
  unfold invβ
  simp [show rel.length - 1 + 1 = rel.length by omega]

theorem mulβ_zero_coord (rel : List ℤ) (x : QV rel) (hpos : 0 < rel.length) :
    mulβ rel x ⟨0, hpos⟩ = (rel.getD 0 0 : ℚ) * x ⟨rel.length - 1, by omega⟩ := by
  rw [mulβ_apply]
  simp

theorem mulβ_invβ (rel : List ℤ) (h0 : (rel.getD 0 0 : ℚ) ≠ 0) (y : QV rel) :
    mulβ rel (invβ rel y) = y := by
  funext i
  have hpos : 0 < rel.length := Fin.pos i
  by_cases hi : i.val = 0
  · have : i = ⟨0, hpos⟩ := Fin.ext hi
    rw [this, mulβ_zero_coord, invβ_last rel y hpos]
    field_simp
  · have hlt : i.val - 1 + 1 < rel.length := by have := i.isLt; omega
    have hne : ¬ (i.val - 1 + 1 = rel.length) := by have := i.isLt; omega
    have hi1 : i.val - 1 + 1 = i.val := by omega
    rw [mulβ_apply, invβ_last rel y hpos]
    have hx : invβ rel y ⟨i.val - 1, by have := i.isLt; omega⟩ =
        y i - (rel.getD i.val 0 : ℚ) * (y ⟨0, hpos⟩ / (rel.getD 0 0 : ℚ)) := by
      unfold invβ
      rw [if_neg (by simpa using hne), dif_pos (by simpa using hlt)]
      congr 2
      · exact Fin.ext (by simp; omega)
      · simp [hi1]
    simp only [dif_neg hi]
    rw [hx]
    ring

theorem invβ_mulβ (rel : List ℤ) (h0 : (rel.getD 0 0 : ℚ) ≠ 0) (x : QV rel) :
    invβ rel (mulβ rel x) = x := by
  funext j
  have hpos : 0 < rel.length := Fin.pos j
  by_cases hj : j.val + 1 = rel.length
  · have hjl : j = ⟨rel.length - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hjl, invβ_last rel _ hpos, mulβ_zero_coord]
    field_simp
  · have hlt : j.val + 1 < rel.length := by have := j.isLt; omega
    have hlast : (invβ rel (mulβ rel x)) j = (mulβ rel x) ⟨j.val + 1, hlt⟩ -
        (rel.getD (j.val + 1) 0 : ℚ) * ((mulβ rel x) ⟨0, hpos⟩ / (rel.getD 0 0 : ℚ)) := by
      simp [invβ, hj, hlt]
    rw [hlast, mulβ_zero_coord, mulβ_apply]
    have hne0 : ¬ (j.val + 1 = 0) := by omega
    simp only [dif_neg hne0]
    have : (⟨j.val + 1 - 1, by omega⟩ : Fin rel.length) = j := Fin.ext (by simp)
    rw [this]
    field_simp
    ring

theorem cast_mulβ (rel : List ℤ) (x : QV rel) :
    (fun i => ((mulβ rel x) i : ℝ)) =
      (realGreedyCompanion rel).mulVec (fun i => (x i : ℝ)) := by
  ext i
  simp [mulβ, realGreedyCompanion, Matrix.mulVec, dotProduct]

theorem cast_mulβ_iter (rel : List ℤ) (k : ℕ) (x : QV rel) :
    (fun i => (((mulβ rel)^[k] x) i : ℝ)) =
      (fun w => (realGreedyCompanion rel).mulVec w)^[k] (fun i => (x i : ℝ)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, cast_mulβ]

end Foundations.Substitutions
