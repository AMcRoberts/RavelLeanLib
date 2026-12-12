import Mathlib

/-!
# The exponential chart on matrices (step 1 toward the closed-subgroup chart)

With the `L∞`-operator norm, `exp : Mat → Mat` has strict derivative `id` at `0`, so the inverse
function theorem gives an open partial homeomorphism `expChart` whose source is a neighbourhood
of `0`: a local logarithm near the identity.
-/

namespace Foundations.Substitutions.WilsonTick

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable (m : ℕ)

/-- Complex square matrices of size `m + 1`. -/
abbrev MatC := Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ

theorem exp_strict :
    HasStrictFDerivAt (NormedSpace.exp : MatC m → MatC m)
      ((ContinuousLinearEquiv.refl ℝ (MatC m) : MatC m ≃L[ℝ] MatC m) : MatC m →L[ℝ] MatC m) 0 := by
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := MatC m)
  convert h using 1 <;> rfl

/-- The local exponential chart near `0`. -/
def expChart : OpenPartialHomeomorph (MatC m) (MatC m) :=
  (exp_strict m).toOpenPartialHomeomorph _

theorem expChart_coe : ⇑(expChart m) = NormedSpace.exp :=
  (exp_strict m).toOpenPartialHomeomorph_coe

theorem zero_mem_expChart_source : (0 : MatC m) ∈ (expChart m).source :=
  (exp_strict m).mem_toOpenPartialHomeomorph_source

theorem one_mem_expChart_target : (1 : MatC m) ∈ (expChart m).target := by
  have := (expChart m).map_source (zero_mem_expChart_source m)
  rwa [expChart_coe, NormedSpace.exp_zero] at this


/-! ## The key lemma of the closed-subgroup theorem -/

section Key

variable {m}

/-- Natural multiples approximating `t ≥ 0`: `⌊t / c⌋₊ · c → t` as `c → 0⁺`. -/
theorem floor_mul_tendsto {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc0 : Filter.Tendsto c Filter.atTop (nhds 0))
    {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun k => (⌊t / c k⌋₊ : ℝ) * c k) Filter.atTop (nhds t) := by
  have hup : ∀ k, (⌊t / c k⌋₊ : ℝ) * c k ≤ t := fun k => by
    have := Nat.floor_le (div_nonneg ht (hc k).le)
    calc (⌊t / c k⌋₊ : ℝ) * c k ≤ t / c k * c k := mul_le_mul_of_nonneg_right this (hc k).le
      _ = t := div_mul_cancel₀ t (hc k).ne'
  have hlo : ∀ k, t - c k ≤ (⌊t / c k⌋₊ : ℝ) * c k := fun k => by
    have := Nat.lt_floor_add_one (t / c k)
    have h2 : t / c k * c k < ((⌊t / c k⌋₊ : ℝ) + 1) * c k := mul_lt_mul_of_pos_right this (hc k)
    rw [div_mul_cancel₀ t (hc k).ne'] at h2
    linarith
  have hlow : Filter.Tendsto (fun k => t - c k) Filter.atTop (nhds t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hc0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hlo hup

/-- **Key lemma.** If `S` is closed, closed under natural powers, and `exp X_k ∈ S` with
`X_k → 0`, `X_k ≠ 0`, `X_k / ‖X_k‖ → X`, then `exp (t X) ∈ S` for every `t ≥ 0`. -/
theorem exp_mem_of_limit_direction {S : Set (MatC m)} (hS : IsClosed S)
    (hpow : ∀ U ∈ S, ∀ n : ℕ, U ^ n ∈ S)
    {Xs : ℕ → MatC m} (hmem : ∀ k, NormedSpace.exp (Xs k) ∈ S) (hne : ∀ k, Xs k ≠ 0)
    (h0 : Filter.Tendsto Xs Filter.atTop (nhds 0)) {X : MatC m}
    (hdir : Filter.Tendsto (fun k => ‖Xs k‖⁻¹ • Xs k) Filter.atTop (nhds X))
    {t : ℝ} (ht : 0 ≤ t) : NormedSpace.exp (t • X) ∈ S := by
  set c := fun k => ‖Xs k‖
  have hc : ∀ k, 0 < c k := fun k => norm_pos_iff.mpr (hne k)
  have hc0 : Filter.Tendsto c Filter.atTop (nhds 0) := by simpa [c] using h0.norm
  have hn := floor_mul_tendsto hc hc0 ht
  have hlim : Filter.Tendsto (fun k => ((⌊t / c k⌋₊ : ℝ) * c k) • (‖Xs k‖⁻¹ • Xs k))
      Filter.atTop (nhds (t • X)) := hn.smul hdir
  have heq : ∀ k, ((⌊t / c k⌋₊ : ℝ) * c k) • (‖Xs k‖⁻¹ • Xs k) = (⌊t / c k⌋₊ : ℕ) • Xs k :=
    fun k => by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hc k).ne', mul_one, Nat.cast_smul_eq_nsmul]
  have hexp := (NormedSpace.exp_continuous.tendsto (t • X)).comp hlim
  refine hS.mem_of_tendsto hexp (Filter.Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply, heq k]
  rw [NormedSpace.exp_nsmul]
  exact hpow _ (hmem k) _

/-- **Key lemma, all real `t`.** With `S` also closed under matrix inverses. -/
theorem exp_mem_of_limit_direction_all {S : Set (MatC m)} (hS : IsClosed S)
    (hpow : ∀ U ∈ S, ∀ n : ℕ, U ^ n ∈ S) (hinv : ∀ U ∈ S, U⁻¹ ∈ S)
    {Xs : ℕ → MatC m} (hmem : ∀ k, NormedSpace.exp (Xs k) ∈ S) (hne : ∀ k, Xs k ≠ 0)
    (h0 : Filter.Tendsto Xs Filter.atTop (nhds 0)) {X : MatC m}
    (hdir : Filter.Tendsto (fun k => ‖Xs k‖⁻¹ • Xs k) Filter.atTop (nhds X)) (t : ℝ) :
    NormedSpace.exp (t • X) ∈ S := by
  rcases le_total 0 t with ht | ht
  · exact exp_mem_of_limit_direction hS hpow hmem hne h0 hdir ht
  · have h := exp_mem_of_limit_direction hS hpow hmem hne h0 hdir (neg_nonneg.mpr ht)
    have e : NormedSpace.exp (t • X) = (NormedSpace.exp ((-t) • X))⁻¹ := by
      rw [show t • X = -((-t) • X) by rw [neg_smul, neg_neg]]
      exact Matrix.exp_neg _
    rw [e]
    exact hinv _ h

end Key

/-- **exp is bi-Lipschitz near `0`** (constants `1/2` and `3/2`). -/
theorem exp_bilipschitz : ∃ δ > 0, ∀ x y : MatC m, ‖x‖ < δ → ‖y‖ < δ →
    ‖x - y‖ / 2 ≤ ‖NormedSpace.exp x - NormedSpace.exp y‖ ∧
      ‖NormedSpace.exp x - NormedSpace.exp y‖ ≤ 3 / 2 * ‖x - y‖ := by
  obtain ⟨s, hs, happ⟩ := (exp_strict m).approximates_deriv_on_nhds (c := 1 / 2) (Or.inr (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  have hxs : x ∈ s := hball (by simpa using hx)
  have hys : y ∈ s := hball (by simpa using hy)
  have h := happ x hxs y hys
  change ‖NormedSpace.exp x - NormedSpace.exp y - (x - y)‖ ≤ ((1 / 2 : NNReal) : ℝ) * ‖x - y‖ at h
  push_cast at h
  have t1 := norm_sub_norm_le (NormedSpace.exp x - NormedSpace.exp y) (x - y)
  have t2 := norm_sub_norm_le (x - y) (NormedSpace.exp x - NormedSpace.exp y)
  rw [norm_sub_rev (x - y)] at t2
  constructor <;> linarith

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.exp_mem_of_limit_direction_all
#print axioms Foundations.Substitutions.WilsonTick.exp_bilipschitz
