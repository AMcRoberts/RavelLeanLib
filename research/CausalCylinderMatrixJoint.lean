import research.CausalCylinderMatrixRetention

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
theorem matrix_calibration {c : ℝ} (cal : S.Calibrated c)
    (collapse : Tendsto (rawDet g slope m o 2) atTop (𝓝 0)) :
    Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)) :=
  (raw_grid_unique B Q hs hg cal.1).mpr ((test_preserves B Q hs hg cal).mp collapse)

theorem spectral_calibration {c : ℝ} (cp : 0 < c) :
    Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)) ↔
    Tendsto (census (visible B Q hg hs)) atTop (𝓝 (target g / c^2 / 40320)) :=
  profile_test B Q hs hg (div_pos (Wick.amplitude_positive hg) (pow_pos cp 2))

include hg hs in
theorem same_record (L : RatioLimit g slope m o r) {c : ℝ} (cp : 0 < c)
    (cal : Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)))
    (data : ReadingsAt B Q hg hs L cp) :
    (∃ a : ℝ, 0 < a ∧ Tendsto (LocalHull.price S) atTop (𝓝 a)) ∧
    ∀ d, ∀ pos : 0 < d, UVRead (fun t => d^2 * Source.observed B Q hg hs t) (target g) →
      ReadingsAt B Q hg hs L pos := by
  rw [exact_value B Q hs] at cal
  refine ⟨⟨_,div_pos (Wick.amplitude_positive hg) (pow_pos cp 2),cal⟩,?_⟩
  intro d dp uv
  have eq := unique_factor (S := S) (c := c) (d := d) ⟨cp,cal⟩
    ((LocalHull.calibrated_iff B Q hs hg).mpr ⟨dp,uv⟩) hg
  subst d
  exact data

theorem joint_from_matrices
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
        ∃ c : ℝ, ∃ cp : 0 < c, Tendsto (reading g slope m o) atTop (𝓝 (target g / c^2)) ∧
          ReadingsAt B Q hg hs L cp) :
    JointExistence := by
  apply joint_from_pairs
  intro g hg
  obtain ⟨s,hs,A,W,h⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,c,cp,lim,data⟩ := h K B Q L
  exact ⟨pay,same_record B Q hg hs L cp lim data⟩

#print axioms matrix_calibration
#print axioms spectral_calibration
#print axioms joint_from_matrices
end
end NativePisotInterface.Singular.Past.Wilson
