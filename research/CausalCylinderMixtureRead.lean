import research.CausalCylinderReadAxis
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F}

open PhaseDifference (local_test_exists)
open Orbit Bands.Wordwise

theorem pin (S : Row g slope m o hm F) (P : Points 2 → ℂ)
    (ct : ContinuousOn P (WilsonFamily.separated 2))
    (eq : ∀ t : WilsonFamily.SeparatedTest 2, (∫ x, t x * P x) = ∫ x, t x * S.kernel x)
    {x : Points 2} (hx : genericPair x) : P x = S.kernel x := by
  by_contra ne
  let ε := dist (P x) (S.kernel x) / 2
  have ep : 0 < ε := half_pos (dist_pos.mpr ne)
  have sep := CloverNative.separated hx
  have cont := ct.continuousAt ((WilsonFamily.separated 2).isOpen.mem_nhds sep)
  obtain ⟨r,rp,h⟩ := Metric.continuousAt_iff.mp cont ε ep
  obtain ⟨d,dp,b⟩ := S.pair.localRead.localized x hx ε ep
  obtain ⟨w⟩ := local_test_exists sep (lt_min rp dp)
  have near := w.estimate ct ep (fun _ m => (h ((Metric.mem_ball.mp m).trans_le
    (min_le_left _ _))).le)
  rw [eq] at near
  have other := b _ (min_le_right r d) w
  rw [dist_comm] at near
  exact (lt_irrefl _) ((dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt near other).trans_eq (add_halves _)))

variable {N : ℕ → ℕ} {hN : StrictMono N} {u : ℝ}
    (T : Hierarchy (model g slope N hN))
    (recon : T.Reconstructed)
    (matchWords : Matched T (centeredAnswers (scaledAnswers S.answers u)))

def meanPair := T.correlation none (T.project ∘ labels 1)

include recon matchWords in
theorem matching (t : WilsonFamily.SeparatedTest 2) :
    (∫ x, t x * meanPair T x) =
    ∫ x, t x * Bands.Wordwise.extend (centeredAnswers
      (scaledAnswers S.answers u)) (labels 1) x := by
  apply integral_congr_ae
  filter_upwards [matchWords 2 (labels 1)] with x ht
  by_cases z : t x = 0
  · simp [z]
  have sep := t.tsupport_subset (subset_tsupport _ z)
  rw [meanPair,← recon.mixture (T.project ∘ labels 1) x sep,ht sep]

/-- The trace pair uses only the two native scalar basis letters. The
channel multiplier is one at those letters for every value of the ratio. -/
theorem same_grid (u : ℝ) (S : Row g slope m o hm F) (t : WilsonFamily.SeparatedTest 2) :
    (∫ x, t x * Bands.Wordwise.extend (centeredAnswers
      (scaledAnswers S.answers u)) (labels 1) x) = ∫ x, t x * S.kernel x := by
  have only (a : Letters 2) (nz : Bands.weight (labels 1) a ≠ 0) :
      a = fun _ => none := by
    funext i
    cases h : a i with
    | none => rfl
    | some z =>
      apply False.elim
      apply nz
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h]; rfl)
  have safe : NoSlice (labels 1) := by
    intro a nz i
    rw [only a nz]
    simp [promote,traceLetter]
  have exactPair : Bands.Wordwise.extend (centeredAnswers (scaledAnswers S.answers u)) (labels 1) =
      Bands.Wordwise.extend S.answers (labels 1) := by
    funext x
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : Bands.weight (labels 1) a = 0
    · rw [h,zero_mul,zero_mul]
    rw [only a h]
    simp [centeredAnswers,scaledAnswers,multiplier,Function.comp_def,placeLetter,Orbit.channel,promote]
  rw [exactPair]
  exact tendsto_nhds_unique (Orbit.joint_limit (S.pairs (labels 1) t (.inl safe)))
    (Orbit.joint_limit (S.pair.smeared.2 t))

include recon matchWords in
theorem tested (t : WilsonFamily.SeparatedTest 2) :
    (∫ x, t x * meanPair T x) = ∫ x, t x * S.kernel x :=
  (matching (S := S) T recon matchWords t).trans (same_grid u S t)

include recon matchWords in
theorem mean_ae : meanPair T =ᵐ[volume] S.kernel := by
  filter_upwards [generic_ae] with x hx
  exact pin S _ (recon.smooth none (T.project ∘ labels 1)).continuousOn
    (tested (S := S) T recon matchWords) hx

def PhaseLink (c : ℝ) (b : ℂ) : Prop :=
  T.correlation (some T.selected) (traceTags T 2) =ᵐ[volume]
    fun x => (c:ℂ)^2 * meanPair T x + b

include recon matchWords in
theorem select {c : ℝ} {b : ℂ} (link : PhaseLink T c b) : Selected S T c b := by
  unfold PhaseLink at link
  unfold Selected
  filter_upwards [link,mean_ae (S := S) T recon matchWords] with x h a
  exact h.trans (by rw [a])

#print axioms same_grid
#print axioms mean_ae
#print axioms select

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

