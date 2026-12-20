import Foundations.Substitutions.WilsonTick.PhaseDifferenceAssembly
import Foundations.Substitutions.WilsonTick.PhaseWilsonStencil

/-! # Direct Wilson transfer for reflected point configurations -/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ} {n : ℕ}


variable (T : Hierarchy C) {G : YM.Gauge} {L : YM.Register G} {a : YM.Axis}
  {S : T.Character → YM.Table L} {tag : L.Token → T.Tag}
  (tables : ∀ i, (S i).Hierarchy) (e : Realizes T S tag)

def WilsonBound {ι : Type} [Fintype ι] (tag : L.Token → T.Tag)
    (x : ι → YM.OS.Future L a) (c : ι → ℂ) (o : ℕ → ℕ) (m : ℝ) :=
  ∃ K t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
    Upper T o (shiftedPoints T tag x c t) (K * Real.exp (-m*t))

include tables e in
theorem point_ratio (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {ι : Type} [Fintype ι] (x : ι → YM.OS.Future L a) (c : ι → ℂ)
    (paid : WilsonBound T tag x c o m)
    (n : ℕ) {s t : ℝ} (hs : 0 < s) (st : s < t) :
    second (combination (S T.selected) x c) n t ≤ Real.exp (-m*(t-s)) *
      second (combination (S T.selected) x c) n s := by
  have : IsProbabilityMeasure T.phaseMeasure := h.reconstruction.normalized
  have : T.phaseMeasure.IsOpenPosMeasure := h.reconstruction.fullSupport
  obtain ⟨K,t₀,pay⟩ := paid
  have cont := combination_cont (continuous_words T h.reconstruction e) x c
  have avg (u : ℝ) (hu : t₀ ≤ u) :
      (∫ i, second (combination (S i) x c) 1 u ∂T.phaseMeasure) ≤ K * Real.exp (-m*u) := by
    have z := mean_le_of_upper T h _ (pay u hu)
    simp_rw [eval_shifted T e] at z
    exact z
  obtain ⟨_,_,bound⟩ := increment_bound (B := fun i => combination (S i) x c) cont hm avg n
  exact transfer_diff (B := fun i => combination (S i) x c)
    (fun i => combination_reflected (tables i) x c) cont
    (Nat.cast_nonneg _) bound T.selected hs st

def WilsonDetected {G : YM.Gauge} {L : YM.Register G}
    (S : T.Character → YM.Table L) (tag : L.Token → T.Tag) (a : YM.Axis)
    (o : ℕ → ℕ) (m : ℝ) (v : T.H.carrier) : Prop :=
  ∃ (n : ℕ → ℕ) (x : ∀ k, Fin (n k) → YM.OS.Future L a)
    (c : ∀ k, Fin (n k) → ℂ),
    let B := fun k i => combination (S i) (x k) (c k)
    (∀ k, WilsonBound T tag (x k) (c k) o m) ∧
    ∀ t : ℝ, 0 < t →
      Tendsto (fun k => B k T.selected t - B k T.selected (t+1)) atTop
        (𝓝 (connected T.theory v t - connected T.theory v (t+1)))

include tables e in
theorem wilson_ratio (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {v : T.H.carrier} (w : WilsonDetected T S tag a o m v)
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
      (Eventually.of_forall fun k => point_ratio T tables e h hm (x k) (c k) (p k) n hs st)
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

include tables e in
theorem wilson_decay (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {v : T.H.carrier} (w : WilsonDetected T S tag a o m v) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → connected T.theory v t ≤ K * Real.exp (-m*t) := by
  let M := (T.theory.energyMomentum.diagonal (centered T.theory v)).real univ
  have hp : 0 ≤ M := measureReal_nonneg
  have b {t : ℝ} (ht : 0 ≤ t) := connected_bound T.theory h.reconstruction.axioms v ht
  refine ⟨M * Real.exp m,fun t ht => ?_⟩
  rw [mul_assoc,← Real.exp_add]
  by_cases le : t ≤ 1
  · exact (b ht).trans (le_mul_of_one_le_right hp (Real.one_le_exp_iff.mpr (by nlinarith)))
  have a := wilson_ratio T tables e h hm w zero_lt_one (lt_of_not_ge le)
  rw [show -m*(t-1) = m + -m*t by ring,mul_comm] at a
  exact a.trans (mul_le_mul_of_nonneg_right (b zero_le_one) (Real.exp_pos _).le)

include tables e in
theorem gap_of_point_limits (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    (detected : ∀ word : List (T.labels.carrier × YangMills.TestFunction),
      WilsonDetected T S tag a o m (T.theory.fields.vector word).1) :
    OAIWightmanMassGapPos T.theory := by
  apply (oai_mass_gap_iff_connected_euclidean_decay T.theory h.reconstruction.axioms).mpr
  refine ⟨m,hm,fun word => ?_⟩
  obtain ⟨K,b⟩ := wilson_decay T tables e h hm (detected word)
  refine ⟨K,fun t ht => ?_⟩
  have e := b t ht
  unfold connected vacuumPart at e
  rw [Complex.ofReal_pow] at e
  exact e

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.gap_of_point_limits
