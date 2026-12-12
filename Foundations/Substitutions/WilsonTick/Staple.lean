import Foundations.Substitutions.WilsonTick.Energy
import Foundations.Substitutions.WilsonTick.Plaquette

/-! The staple of a link in the actual Wilson action.

For a face `p` and a position `k` on it, `staple U p k` is the ordered product of the other three
factors (starred when the face uses the link backwards).

* `staple_trace`: `Re tr (face p) = Re tr (U_e · staple)` with `e = flink p k` (cyclicity).
* `staple_sum`: for faces `p ∈ P` that each use `e` at position `k p`,
  `∑_{p ∈ P} (1 - price p) = Re tr (U_e · S) / r` with `S = ∑ staple`.
* `re_trace_le`: `Re tr (A B) ≤ ‖A‖ ‖B‖` (Frobenius Cauchy–Schwarz).
* `staple_event`: `√r · ∑_{p ∈ P} (1 - price p) ≤ ‖S‖`, so the staple is large when the total
  deficit of the incident faces is small.
* `staple_markov`: unconditionally, the weighted measure of the configurations whose incident
  deficit exceeds `θ` is at most `|P| · ⟨energy⟩ / (#sites · θ)` (by `face_mean_le`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset MeasureTheory YM YM.Lattice YM.Wilson
open scoped Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {G : Gauge} {n : Side}

/-- The staple of face `p` at position `k`. -/
def staple (U : Config G n) (p : Face (Per n)) (k : Fin 4) : G.Mat :=
  if (fsteps p k).neg then star (Xm U p (k + 1) * Xm U p (k + 2) * Xm U p (k + 3))
  else Xm U p (k + 1) * Xm U p (k + 2) * Xm U p (k + 3)

lemma face_mat (U : Config G n) (p : Face (Per n)) :
    G.mat (faceValue U p) = Xm U p 0 * Xm U p 1 * Xm U p 2 * Xm U p 3 := by
  rw [face_list, mat_prod]
  simp [List.ofFn_succ, Xm, mul_assoc]

lemma Xm_at (U : Config G n) (p : Face (Per n)) (k : Fin 4) :
    Xm U p k = if (fsteps p k).neg then star (G.mat (U (flink p k))) else G.mat (U (flink p k)) := by
  unfold Xm flink Step.read; split_ifs <;> simp

lemma re_trace_star (M : G.Mat) : (star M).trace.re = M.trace.re := by
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]; simp

/-- Cyclic rotation of the four factors. -/
lemma trace_rot (X : Fin 4 → G.Mat) (k : Fin 4) :
    (X 0 * X 1 * X 2 * X 3).trace = (X k * (X (k + 1) * X (k + 2) * X (k + 3))).trace := by
  fin_cases k
  · simp [mul_assoc]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [show X 0 * X 1 * X 2 * X 3 = X 0 * (X 1 * X 2 * X 3) by noncomm_ring, Matrix.trace_mul_comm]
    congr 1 <;> simp [mul_assoc]
  · rw [show X 0 * X 1 * X 2 * X 3 = (X 0 * X 1) * (X 2 * X 3) by noncomm_ring, Matrix.trace_mul_comm]
    congr 1 <;> simp [mul_assoc]
  · rw [show X 0 * X 1 * X 2 * X 3 = (X 0 * X 1 * X 2) * X 3 by noncomm_ring, Matrix.trace_mul_comm]
    congr 1 <;> simp [mul_assoc]

/-- **Staple identity** on one face. -/
theorem staple_trace (U : Config G n) (p : Face (Per n)) (k : Fin 4) :
    (G.mat (faceValue U p)).trace.re = (G.mat (U (flink p k)) * staple U p k).trace.re := by
  rw [face_mat, trace_rot (Xm U p) k]
  set R := Xm U p (k + 1) * Xm U p (k + 2) * Xm U p (k + 3)
  unfold staple
  rw [Xm_at U p k]
  split_ifs
  · -- backward: `Re tr (star M · R) = Re tr (M · star R)`
    rw [← re_trace_star (star (G.mat (U (flink p k))) * R), star_mul, star_star, Matrix.trace_mul_comm]
  · rfl

/-- **Staple sum**: total deficit of the incident faces through one staple. -/
theorem staple_sum (U : Config G n) (e : Edge (Site n)) (P : Finset (Face (Per n)))
    (k : Face (Per n) → Fin 4) (hk : ∀ p ∈ P, flink p (k p) = e) :
    ∑ p ∈ P, (1 - G.price (faceValue U p)) =
      (G.mat (U e) * ∑ p ∈ P, staple U p (k p)).trace.re / G.repDim := by
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [price_ntr, ntr, staple_trace U p (k p), hk p hp]
  ring

/-- Frobenius Cauchy–Schwarz for the real trace. -/
theorem re_trace_le (A B : G.Mat) : (A * B).trace.re ≤ ‖A‖ * ‖B‖ := by
  have hA : ‖A‖ = Real.sqrt (∑ q : Fin G.repDim × Fin G.repDim, ‖A q.1 q.2‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    simp_rw [Real.rpow_two]
  have hB : ‖B‖ = Real.sqrt (∑ q : Fin G.repDim × Fin G.repDim, ‖B q.2 q.1‖ ^ 2) := by
    rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Real.rpow_two]
  calc (A * B).trace.re ≤ ‖(A * B).trace‖ := Complex.re_le_norm _
    _ = ‖∑ q : Fin G.repDim × Fin G.repDim, A q.1 q.2 * B q.2 q.1‖ := by
        simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ ∑ q : Fin G.repDim × Fin G.repDim, ‖A q.1 q.2‖ * ‖B q.2 q.1‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp [norm_mul]))
    _ ≤ Real.sqrt (∑ q : Fin G.repDim × Fin G.repDim, ‖A q.1 q.2‖ ^ 2) *
          Real.sqrt (∑ q : Fin G.repDim × Fin G.repDim, ‖B q.2 q.1‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = ‖A‖ * ‖B‖ := by rw [hA, hB]

/-- **Staple event**: the staple is at least `√r` times the incident total `∑ (1 - price)`. -/
theorem staple_event (U : Config G n) (e : Edge (Site n)) (P : Finset (Face (Per n)))
    (k : Face (Per n) → Fin 4) (hk : ∀ p ∈ P, flink p (k p) = e) :
    Real.sqrt G.repDim * ∑ p ∈ P, (1 - G.price (faceValue U p)) ≤ ‖∑ p ∈ P, staple U p (k p)‖ := by
  have hr : (0 : ℝ) < G.repDim := by exact_mod_cast G.dimPos
  have hs : 0 < Real.sqrt G.repDim := Real.sqrt_pos.2 hr
  rw [staple_sum U e P k hk]
  have h1 := re_trace_le (G.mat (U e)) (∑ p ∈ P, staple U p (k p))
  rw [Gauge.unitary_frob (G.mat_mul_star _)] at h1
  have hsq : Real.sqrt G.repDim * Real.sqrt G.repDim = G.repDim := Real.mul_self_sqrt hr.le
  calc Real.sqrt G.repDim * ((G.mat (U e) * ∑ p ∈ P, staple U p (k p)).trace.re / G.repDim)
      ≤ Real.sqrt G.repDim * (Real.sqrt G.repDim * ‖∑ p ∈ P, staple U p (k p)‖ / G.repDim) := by
        gcongr
    _ = ‖∑ p ∈ P, staple U p (k p)‖ := by
        rw [← mul_div_assoc, ← mul_assoc, hsq]; field_simp

/-- **Unconditional staple estimate** (Markov with translation invariance): the weighted mass of
configurations whose incident deficit `∑_{p ∈ P} price p` exceeds `θ > 0`. -/
theorem staple_markov (β : ℝ) (P : Finset (Face (Per n))) {θ : ℝ} (hθ : 0 < θ) :
    ∫ U, (if θ ≤ ∑ p ∈ P, G.price (faceValue U p) then 1 else 0) * bare β U ∂(prior G n) ≤
      P.card * ((∫ U, energy U * bare β U ∂(prior G n)) / Fintype.card (Site n)) / θ := by
  have hcont : ∀ p : Face (Per n), Continuous fun U : Config G n => G.price (faceValue U p) * bare β U :=
    fun p => by unfold faceValue; fun_prop
  have hint : ∀ p : Face (Per n), Integrable (fun U => G.price (faceValue U p) * bare β U) (prior G n) :=
    fun p => (hcont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : Config G n, (if θ ≤ ∑ p ∈ P, G.price (faceValue U p) then 1 else 0) * bare β U ≤
      (∑ p ∈ P, G.price (faceValue U p) * bare β U) / θ := by
    intro U
    have hb := (bare_pos β U).le
    rw [← Finset.sum_mul, le_div_iff₀ hθ]
    split_ifs with h
    · nlinarith
    · have hs := Finset.sum_nonneg (s := P) fun p _ => (G.price_range (faceValue U p)).1
      simp only [zero_mul]
      nlinarith [mul_nonneg hs hb]
  have hmeas : Measurable fun U : Config G n =>
      (if θ ≤ ∑ p ∈ P, G.price (faceValue U p) then (1 : ℝ) else 0) * bare β U := by
    refine Measurable.mul ?_ (measurable_bare β)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const (Finset.measurable_sum _ fun p _ => by
      unfold faceValue; fun_prop)
  have hbd : Integrable (fun U : Config G n =>
      (if θ ≤ ∑ p ∈ P, G.price (faceValue U p) then (1 : ℝ) else 0) * bare β U) (prior G n) := by
    refine Integrable.mono' (bare_integrable β) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hb := bare_pos β U
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb]
    split_ifs <;> simp [hb.le]
  have hsum : Integrable (fun U => (∑ p ∈ P, G.price (faceValue U p) * bare β U) / θ) (prior G n) :=
    (integrable_finsetSum P fun p _ => hint p).div_const θ
  calc ∫ U, (if θ ≤ ∑ p ∈ P, G.price (faceValue U p) then 1 else 0) * bare β U ∂(prior G n)
      ≤ ∫ U, (∑ p ∈ P, G.price (faceValue U p) * bare β U) / θ ∂(prior G n) :=
        integral_mono hbd hsum hpt
    _ = (∑ p ∈ P, ∫ U, G.price (faceValue U p) * bare β U ∂(prior G n)) / θ := by
        rw [integral_div, integral_finsetSum _ fun p _ => hint p]
    _ ≤ (∑ _p ∈ P, (∫ U, energy U * bare β U ∂(prior G n)) / Fintype.card (Site n)) / θ :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => face_mean_le β p) hθ.le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end

end Foundations.Substitutions.WilsonTick.Orient
