import research.CausalCylinderMatrixJoint

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o r : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)

open SpaceTime.Source

local notation "R" => SpaceTime.translations (native B Q)
open LocalHull

open LocalHull.Tangent

variable (hg : g.IsSimple) (hs : 0 < slope)

include B Q hs hg in
theorem retained (paid : PaidSheets K.law)
    (collapse : Fades g slope m o) :
    ∃ c : ℝ, S.Calibrated c ∧
      Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)) ∧
      Tendsto (census (visible B Q hg hs)) atTop (𝓝 (target g / c^2 / 40320)) ∧
      ∀ V : Ultrafilter ℝ, (V : Filter ℝ) ≤ 𝓝[>] 0 →
        CloverNative.UV.Physical (Source.observed B Q hg hs) V (Tangent.profile (target g / c^2)) ∧
        CloverNative.UV.Physical (Source.omitted B Q hg hs) V 0 := by
  obtain ⟨i,fit,sum⟩ := paid
  obtain ⟨c,cal⟩ := scale_from_atg hg hs K fit ((joint_sheet_price K.law i).mpr sum)
  have lim := matrix_calibration B Q hg hs cal ((collapse_iff B Q hs hg).mpr collapse)
  refine ⟨c,cal,lim,(spectral_calibration B Q hg hs cal.1).mp lim,?_⟩
  rw [exact_value B Q hs] at lim
  have vis := (direct B Q hs hg).mp lim
  have gone := (fades_iff B Q hs hg).mp collapse
  intro V fine
  obtain ⟨μ,ν,obs,miss,_⟩ := shared B Q hg hs fine
  have same : μ = Tangent.profile (target g / c^2) :=
    (Tangent.limit_iff (div_pos (Wick.amplitude_positive hg) (pow_pos cal.1 2)) obs).mpr
      (fun t tp => tendsto_nhds_unique (obs.2.2.2.2 t tp) ((uv_dilate vis tp).mono_left fine))
  have nil : ν = 0 := by
    by_contra ne
    have pos := (UV.limit_nonzero (show UV.LimitMeasure _ ν from ⟨V,fine,miss⟩)).mp ne
    have z := tendsto_nhds_unique (miss.2.2.2.2 1 one_pos) ((uv_dilate gone one_pos).mono_left fine)
    rw [zero_div] at z
    exact pos.ne' z
  exact ⟨same ▸ obs,nil ▸ miss⟩

theorem joint_from_levels
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        PaidSheets K.law ∧ Fades g slope m o ∧
        ∀ c, ∀ cal : S.Calibrated c, ReadingsAt B Q hg hs L cal.1) :
    JointExistence := by
  apply joint_from_matrices
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,budget,fade,build⟩ := inputs K B Q L
  obtain ⟨c,cal,lim,_⟩ := retained B Q hg hs budget fade
  exact ⟨pay,c,cal.1,lim,build c cal⟩

#print axioms retained
#print axioms joint_from_levels
end
end NativePisotInterface.Singular.Past.Wilson
