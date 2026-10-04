import Foundations.Substitutions.GreedyCertificateSoundness
import Foundations.Spectral.CompanionEvaluationBasis

/-!
# The stable energy seminorm of a greedy bound certificate

On the invariant hyperplane `ker ℓβ` the certified Stein form `H` is positive definite
(slab coercivity), and the companion matrix strictly decreases `H`-energy.  Hence
`ν(v) = √(vᵀ H v)` is a norm on `ker ℓβ` (triangle inequality by Cauchy–Schwarz for the
positive semidefinite restriction) for which the companion matrix contracts by an explicit
factor.  This is the exact geometry used to bound tile radii and to certify empty contacts.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open scoped Matrix BigOperators

noncomputable section

variable {rel : List ℤ}

/-- The stable energy of a real vector for the certified Stein form. -/
def stableEnergy (C : GreedyBoundCertificate rel) (v : Fin rel.length → ℝ) : ℝ :=
  realMatrixEnergy (rationalMatrixReal C.stein.form) v

/-- The associated bilinear form. -/
def stableBil (C : GreedyBoundCertificate rel) (v w : Fin rel.length → ℝ) : ℝ :=
  v ⬝ᵥ ((rationalMatrixReal C.stein.form).mulVec w)

theorem stableEnergy_eq (C : GreedyBoundCertificate rel) (v : Fin rel.length → ℝ) :
    stableEnergy C v = stableBil C v v := rfl

theorem form_symm (C : GreedyBoundCertificate rel) (hc : C.check = true) :
    C.stein.form.transpose = C.stein.form :=
  (of_decide_eq_true (C.checked hc).2.2.1).1

theorem stableBil_symm (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (v w : Fin rel.length → ℝ) : stableBil C v w = stableBil C w v := by
  have hs := form_symm C hc
  have hT : (rationalMatrixReal C.stein.form).transpose = rationalMatrixReal C.stein.form := by
    ext i j
    have := congrFun (congrFun hs i) j
    simp only [Matrix.transpose_apply] at this
    simp only [rationalMatrixReal, Matrix.transpose_apply, this]
  unfold stableBil
  rw [Matrix.dotProduct_mulVec, ← hT, Matrix.vecMul_transpose, hT, dotProduct_comm]

theorem stableEnergy_add (C : GreedyBoundCertificate rel) (hc : C.check = true)
    (v w : Fin rel.length → ℝ) :
    stableEnergy C (v + w) = stableEnergy C v + 2 * stableBil C v w + stableEnergy C w := by
  have hs := stableBil_symm C hc w v
  simp only [stableEnergy_eq, stableBil, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    at hs ⊢
  linarith

theorem stableEnergy_smul (C : GreedyBoundCertificate rel) (t : ℝ) (v : Fin rel.length → ℝ) :
    stableEnergy C (t • v) = t ^ 2 * stableEnergy C v := by
  simp [stableEnergy, realMatrixEnergy, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, pow_two, mul_assoc]

theorem stableBil_smul_right (C : GreedyBoundCertificate rel) (t : ℝ) (v w : Fin rel.length → ℝ) :
    stableBil C v (t • w) = t * stableBil C v w := by
  simp [stableBil, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The stable hyperplane. -/
def InStable (β : ℝ) (v : Fin rel.length → ℝ) : Prop := realEvaluation β v = 0

theorem InStable.add {β : ℝ} {v w : Fin rel.length → ℝ} (hv : InStable β v) (hw : InStable β w) :
    InStable β (v + w) := by
  unfold InStable realEvaluation at *
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hv, hw, add_zero]

theorem InStable.smul {β : ℝ} (t : ℝ) {v : Fin rel.length → ℝ} (hv : InStable β v) :
    InStable β (t • v) := by
  unfold InStable realEvaluation at *
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hv, mul_zero]

theorem InStable.sub {β : ℝ} {v w : Fin rel.length → ℝ} (hv : InStable β v) (hw : InStable β w) :
    InStable β (v - w) := by
  have : v - w = v + (-1 : ℝ) • w := by ext i; simp [sub_eq_add_neg]
  rw [this]; exact hv.add (hw.smul _)

theorem stableEnergy_lower (C : GreedyBoundCertificate rel) (hc : C.check = true) {β : ℝ}
    (hb : (C.slab.lower : ℝ) ≤ β ∧ β ≤ (C.slab.upper : ℝ)) {v : Fin rel.length → ℝ}
    (hv : InStable β v) :
    (C.slab.margin : ℝ) * realSquareNorm v ≤ stableEnergy C v := by
  have h := slab_real_parameter_real_vectors C.slab C.stein.form (C.checked hc).2.2.2 β hb v
  have h0 : realEvaluation β v = 0 := hv
  rw [h0] at h
  simpa [stableEnergy] using h

theorem slab_margin_pos (C : GreedyBoundCertificate rel) (hc : C.check = true) :
    (0 : ℝ) < (C.slab.margin : ℝ) := by
  exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.2).2.2.1

theorem stein_margin_pos (C : GreedyBoundCertificate rel) (hc : C.check = true) :
    (0 : ℝ) < (C.stein.margin : ℝ) := by
  exact_mod_cast (of_decide_eq_true (C.checked hc).2.2.1).2.1

theorem stableEnergy_nonneg (C : GreedyBoundCertificate rel) (hc : C.check = true) {β : ℝ}
    (hb : (C.slab.lower : ℝ) ≤ β ∧ β ≤ (C.slab.upper : ℝ)) {v : Fin rel.length → ℝ}
    (hv : InStable β v) : 0 ≤ stableEnergy C v := by
  have h := stableEnergy_lower C hc hb hv
  have h2 : 0 ≤ realSquareNorm v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3 := slab_margin_pos C hc
  nlinarith

/-- Cauchy–Schwarz for the positive semidefinite restriction to the stable hyperplane. -/
theorem stableBil_sq_le (C : GreedyBoundCertificate rel) (hc : C.check = true) {β : ℝ}
    (hb : (C.slab.lower : ℝ) ≤ β ∧ β ≤ (C.slab.upper : ℝ)) {v w : Fin rel.length → ℝ}
    (hv : InStable β v) (hw : InStable β w) :
    (stableBil C v w) ^ 2 ≤ stableEnergy C v * stableEnergy C w := by
  have hq : ∀ t : ℝ, 0 ≤ stableEnergy C w * (t * t) + (2 * stableBil C v w) * t +
      stableEnergy C v := by
    intro t
    have h := stableEnergy_nonneg C hc hb (hv.add (hw.smul t))
    rw [stableEnergy_add C hc, stableEnergy_smul, stableBil_smul_right] at h
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

theorem sqrt_stableEnergy_add_le (C : GreedyBoundCertificate rel) (hc : C.check = true) {β : ℝ}
    (hb : (C.slab.lower : ℝ) ≤ β ∧ β ≤ (C.slab.upper : ℝ)) {v w : Fin rel.length → ℝ}
    (hv : InStable β v) (hw : InStable β w) :
    Real.sqrt (stableEnergy C (v + w)) ≤
      Real.sqrt (stableEnergy C v) + Real.sqrt (stableEnergy C w) := by
  have h0v := stableEnergy_nonneg C hc hb hv
  have h0w := stableEnergy_nonneg C hc hb hw
  have hcs := stableBil_sq_le C hc hb hv hw
  have hb2 : stableBil C v w ≤ Real.sqrt (stableEnergy C v) * Real.sqrt (stableEnergy C w) := by
    rw [← Real.sqrt_mul h0v]
    exact Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_le_left (by positivity)]
  rw [stableEnergy_add C hc]
  nlinarith [Real.sq_sqrt h0v, Real.sq_sqrt h0w]

theorem sqrt_stableEnergy_sub_le (C : GreedyBoundCertificate rel) (hc : C.check = true) {β : ℝ}
    (hb : (C.slab.lower : ℝ) ≤ β ∧ β ≤ (C.slab.upper : ℝ)) {v w : Fin rel.length → ℝ}
    (hv : InStable β v) (hw : InStable β w) :
    Real.sqrt (stableEnergy C (v - w)) ≤
      Real.sqrt (stableEnergy C v) + Real.sqrt (stableEnergy C w) := by
  have : v - w = v + (-1 : ℝ) • w := by ext i; simp [sub_eq_add_neg]
  rw [this]
  have h := sqrt_stableEnergy_add_le C hc hb hv (hw.smul (-1))
  rwa [stableEnergy_smul, neg_one_sq, one_mul] at h

/-- The companion matrix preserves the stable hyperplane. -/
theorem InStable.companion {β : ℝ} (hpos : 0 < rel.length)
    (hroot : β ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℝ) * β ^ (i : ℕ))
    {v : Fin rel.length → ℝ} (hv : InStable β v) :
    InStable β ((realGreedyCompanion rel).mulVec v) := by
  have hz : (β : ℂ) ^ rel.length = ∑ i : Fin rel.length, (rel.getD i.1 0 : ℂ) * (β : ℂ) ^ (i : ℕ) := by
    exact_mod_cast hroot
  have h := companion_evaluation_eigen rel hpos (β : ℂ) hz v
  rw [complexPowerEvaluation_real, complexPowerEvaluation_real] at h
  have h0 : realEvaluation β v = 0 := hv
  have : realEvaluation β ((realGreedyCompanion rel).mulVec v) = β * realEvaluation β v := by
    exact_mod_cast h
  show realEvaluation β _ = 0
  rw [this, h0, mul_zero]

/-- Entrywise bound of the Stein form turns the quadratic form into a multiple of the
squared Euclidean norm. -/
theorem stableEnergy_le (C : GreedyBoundCertificate rel) (δ : ℚ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ i j, |C.stein.form i j| ≤ δ) (v : Fin rel.length → ℝ) :
    stableEnergy C v ≤ ((rel.length : ℝ) ^ 2 * (δ : ℝ)) * realSquareNorm v := by
  have h := real_energy_entrywise_bound (rationalMatrixReal C.stein.form) (δ : ℝ)
    (by exact_mod_cast hδ0) (fun i j => by
      simp only [rationalMatrixReal]
      exact_mod_cast hδ i j) v
  exact (le_abs_self _).trans h

/-- **Contraction of the companion matrix on the stable hyperplane in the energy norm.** -/
theorem stableEnergy_companion_le (C : GreedyBoundCertificate rel) (hc : C.check = true)
    {β : ℝ} (δ : ℚ) (hδ0 : 0 ≤ δ) (hδ : ∀ i j, |C.stein.form i j| ≤ δ)
    (hΛ : (0 : ℝ) < (rel.length : ℝ) ^ 2 * (δ : ℝ)) (v : Fin rel.length → ℝ) :
    stableEnergy C ((realGreedyCompanion rel).mulVec v) ≤
      (1 - (C.stein.margin : ℝ) / ((rel.length : ℝ) ^ 2 * (δ : ℝ))) * stableEnergy C v := by
  have hd := C.real_stein_decrease hc v
  have hup := stableEnergy_le C δ hδ0 hδ v
  set Λ := (rel.length : ℝ) ^ 2 * (δ : ℝ) with hΛdef
  have hε := stein_margin_pos C hc
  have hn : realSquareNorm v * Λ ≥ stableEnergy C v := by linarith
  have : (C.stein.margin : ℝ) * realSquareNorm v ≥ (C.stein.margin : ℝ) * (stableEnergy C v / Λ) := by
    gcongr
    rw [div_le_iff₀ hΛ]; linarith
  have h2 : stableEnergy C ((realGreedyCompanion rel).mulVec v) ≤
      stableEnergy C v - (C.stein.margin : ℝ) * realSquareNorm v := by
    unfold stableEnergy; linarith
  calc _ ≤ stableEnergy C v - (C.stein.margin : ℝ) * (stableEnergy C v / Λ) := by linarith
    _ = _ := by ring

end

end Foundations.Substitutions
