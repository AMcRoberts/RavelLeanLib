import Foundations.Substitutions.WilsonTick.PhaseDifferenceApprox
import Foundations.Substitutions.WilsonTick.PhaseDifferenceTable

/-! # Transfer from approximate Wilson tests to the selected phase

The time step is one. Only the phase average of the difference is compared
to finite Wilson data. The selected phase is reached through full support
and the reflected Gram estimate, before passing to the word limit.
-/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
open CloverSplit (nested)
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ}
  (T : Hierarchy C)

/-- One-sided domination of an average suffices. A list can involve
different arities and can be chosen after time and accuracy. -/
def Compared (o : ℕ → ℕ) (m : ℝ) (B : T.Character → ℝ → ℝ) : Prop :=
  ∃ K t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ ε : ℝ, 0 < ε → ∃ r : List (Read C),
    (∀ x ∈ r, x.summable T) ∧
    (∫ i, second (B i) 1 t ∂T.phaseMeasure) ≤
      (∫ i, (r.map fun x => x.phase T i).sum ∂T.phaseMeasure) + ε ∧
    ∀ᶠ j in atTop, ∀ᶠ N in atTop,
      (r.map fun x => x.finite o (j,N)).sum ≤ K * Real.exp (-m*t) + ε

theorem compared_ratio (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {B : T.Character → ℝ → ℝ}
    (gram : ∀ i, Reflected (B i)) (cont : ∀ t, Continuous fun i => B i t)
    (w : Compared T o m B) (n : ℕ) {s t : ℝ} (hs : 0 < s) (st : s < t) :
    second (B T.selected) n t ≤ Real.exp (-m*(t-s)) * second (B T.selected) n s := by
  have : IsProbabilityMeasure T.phaseMeasure := h.reconstruction.normalized
  have : T.phaseMeasure.IsOpenPosMeasure := h.reconstruction.fullSupport
  obtain ⟨K,t₀,tests⟩ := w
  have avg (u : ℝ) (hu : t₀ ≤ u) :
      (∫ i, second (B i) 1 u ∂T.phaseMeasure) ≤ K * Real.exp (-m*u) := by
    by_contra! bad
    let ε := ((∫ i, second (B i) 1 u ∂T.phaseMeasure) - K * Real.exp (-m*u))/3
    have ep : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
    obtain ⟨r,hi,approx,b⟩ := tests u hu ε ep
    have e := le_of_tendsto (finite_sum_limit T h r hi).1 b
    unfold ε at approx e
    linarith only [e,approx,bad]
  obtain ⟨_,_,bound⟩ := increment_bound cont hm avg n
  exact transfer_diff gram cont (Nat.cast_nonneg _) bound T.selected hs st

/-- The register can contain every field and spectator of the hierarchy.
No bound on the lengths of the words or on the number of summands is fixed. -/
def TableDetected {G : YM.Gauge} {L : YM.Register G}
    (S : T.Character → YM.Table L) (a : YM.Axis)
    (o : ℕ → ℕ) (m : ℝ) (v : T.H.carrier) : Prop :=
  ∃ (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → YM.OS.Future L a)
    (c : ∀ k, Fin (n k) → ℂ),
    let B := fun k i => combination (S i) (x k) (c k)
    (∀ k, Compared T o m (B k)) ∧
    ∀ t : ℝ, 0 < t →
      Tendsto (fun k => B k T.selected t - B k T.selected (t+1)) atTop
        (𝓝 (connected T.theory v t - connected T.theory v (t+1)))

variable {G : YM.Gauge} {L : YM.Register G} {S : T.Character → YM.Table L} {a : YM.Axis}
  (tables : ∀ i, (S i).Hierarchy)
  (continuity : ∀ w : L.Word, YM.Word.distinct w → Continuous fun i => (S i).expect w)

include tables continuity in
theorem table_ratio (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {v : T.H.carrier} (w : TableDetected T S a o m v)
    {s t : ℝ} (hs : 0 < s) (st : s < t) :
    connected T.theory v t ≤ Real.exp (-m*(t-s)) * connected T.theory v s := by
  obtain ⟨n,x,c,p,lim⟩ := w
  let B := fun k i => combination (S i) (x k) (c k)
  let X := connected T.theory v
  have dif (r : ℝ) (hr : 0 < r) (n : ℕ) :
      Tendsto (fun k => B k T.selected r - B k T.selected (r+n)) atTop (𝓝 (X r-X (r+n))) := by
    simp_rw [← telescoping]
    exact tendsto_finsetSum _ fun i _ => lim _ (by positivity)
  have sq (r : ℝ) (hr : 0 < r) (n : ℕ) :
      Tendsto (fun k => second (B k T.selected) n r) atTop (𝓝 (second X n r)) :=
    (dif r hr n).sub (dif (r+n) (by positivity) n)
  have step (n : ℕ) :
      second X n t ≤ Real.exp (-m*(t-s)) * second X n s :=
    le_of_tendsto_of_tendsto (sq t (hs.trans st) n) ((sq s hs n).const_mul _)
      (Eventually.of_forall fun k => compared_ratio T h hm
        (fun i => combination_reflected (tables i) (x k) (c k))
        (combination_cont continuity (x k) (c k)) (p k) n hs st)
  have loss := connected_tendsto T.theory h.reconstruction.axioms v
  have far (r : ℝ) : Tendsto (fun n : ℕ => second X n r) atTop (𝓝 (X r)) := by
    have a : Tendsto (fun n : ℕ => r + (n:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have b : Tendsto (fun n : ℕ => r + (n:ℝ) + (n:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right (Nat.cast_nonneg n)) a
    have e := ((loss.comp a).const_sub (X r)).sub ((loss.comp a).sub (loss.comp b))
    simp only [sub_zero] at e
    exact e
  exact le_of_tendsto_of_tendsto (far t) ((far s).const_mul _) (Eventually.of_forall step)

include tables continuity in
theorem table_decay (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {v : T.H.carrier} (w : TableDetected T S a o m v) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → connected T.theory v t ≤ K * Real.exp (-m*t) := by
  let M := (T.theory.energyMomentum.diagonal (centered T.theory v)).real univ
  have hp : 0 ≤ M := measureReal_nonneg
  have b {t : ℝ} (ht : 0 ≤ t) := connected_bound T.theory h.reconstruction.axioms v ht
  refine ⟨M * Real.exp m,fun t ht => ?_⟩
  rw [mul_assoc,← Real.exp_add]
  by_cases le : t ≤ 1
  · exact (b ht).trans (le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by nlinarith)))
  have a := table_ratio T tables continuity h hm w zero_lt_one (lt_of_not_ge le)
  rw [show -m*(t-1) = m + -m*t by ring,mul_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right (b zero_le_one) (Real.exp_pos _).le)

include tables continuity in
theorem gap_of_table_limits (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    (detected : ∀ word : List (T.labels.carrier × YangMills.TestFunction),
      TableDetected T S a o m (T.theory.fields.vector word).1) :
    OAIWightmanMassGapPos T.theory := by
  apply (oai_mass_gap_iff_connected_euclidean_decay T.theory h.reconstruction.axioms).mpr
  refine ⟨m,hm,fun word => ?_⟩
  obtain ⟨K,b⟩ := table_decay T tables continuity h hm (detected word)
  refine ⟨K,fun t ht => ?_⟩
  have e := b t ht
  unfold connected vacuumPart at e
  rw [Complex.ofReal_pow] at e
  exact e

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.gap_of_table_limits
