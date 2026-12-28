import research.CausalCylinderGridValue
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "X" => TraceSpace S.spectrum
local notation "E" => CrossTime.sectorSpace B

open UV.Recut (radius radius_positive radius_small)
variable (hg : g.IsSimple)

include hs in
theorem split_det (i : ℕ) :
    rawDet g slope m o 2 i = sizeAt B Q i * (price S i + axis S i) := by
  rw [two B Q hs,discriminant,← balance_at B Q hs]
  ring

include hs in
theorem test_bounds (i : ℕ) (cap : axis S i ≤ 1) :
    sizeAt B Q i ^ 2 ≤ rawDet g slope m o 2 i ∧
      rawDet g slope m o 2 i ≤ sizeAt B Q i * 2 := by
  obtain ⟨nn,le⟩ := ordered B Q hs i
  rw [split_det B Q hs,sq]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (size_nonneg B Q i)
    rw [← balance_at B Q hs]
    exact le_add_of_nonneg_of_le nn (le_add_of_nonneg_left nn)
  exact mul_le_mul_of_nonneg_left ((add_le_add (le.trans cap) cap).trans_eq one_add_one_eq_two)
    (size_nonneg B Q i)

include B Q hs hg in
theorem collapse_iff :
    Tendsto (rawDet g slope m o 2) atTop (𝓝 0) ↔ Fades g slope m o := by
  have cap : ∀ᶠ i in atTop, axis S i ≤ 1 := by
    filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i hi
    exact (UV.trace_shape hg hs S.pair.axial S.pair.spectral).2.2.2 _ (radius_positive i) hi.le
  rw [fades_iff B Q hs hg,← size_limit]
  constructor
  · intro h
    have sq : Tendsto (fun i => sizeAt B Q i ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
        (Eventually.of_forall fun _ => sq_nonneg _) (cap.mono fun i hi => (test_bounds B Q hs i hi).1)
    have root := sq.sqrt
    rw [Real.sqrt_zero] at root
    exact root.congr fun i => Real.sqrt_sq (size_nonneg B Q i)
  intro lim
  have high := lim.mul_const 2
  rw [zero_mul] at high
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
    (cap.mono fun i h => (sq_nonneg _).trans (test_bounds B Q hs i h).1)
    (cap.mono fun i h => (test_bounds B Q hs i h).2)

include hg hs in
theorem test_preserves {c : ℝ} (cal : S.Calibrated c) :
    Tendsto (rawDet g slope m o 2) atTop (𝓝 0) ↔
      UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) :=
  (collapse_iff B Q hs hg).trans (preserves B Q hs hg cal)

theorem axial_limit {c : ℝ} (cal : S.Calibrated c) :
    Tendsto (axis S) atTop (𝓝 (target g / c^2)) := by
  have h := cal.2
  have r : Tendsto radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩
  refine ((h.comp r).div_const (c^2)).congr fun i => ?_
  rw [Function.comp_apply,mul_left_comm,mul_div_cancel_left₀ _ (pow_pos cal.1 2).ne']
  rfl

include B Q hs in
theorem retention {c : ℝ} (cal : S.Calibrated c) :
    (∃ b : ℝ, 0 < b ∧ Tendsto (price S) atTop (𝓝 b)) ↔
      ∃ k : ℝ, k < (target g / c^2)^2 ∧ Tendsto (rawDet g slope m o 2) atTop (𝓝 k) := by
  have eq : rawDet g slope m o 2 = discriminant S := funext (two B Q hs)
  rw [eq]
  have lim := axial_limit cal
  constructor
  · rintro ⟨b,bp,hit⟩
    exact ⟨_,sub_lt_self _ (sq_pos_of_pos bp),(limit_iff_det B Q hs lim bp.le).mp hit⟩
  rintro ⟨k,lt,det⟩
  have h := det_calibration B Q hs lim det lt
  exact ⟨_,h.2,h.1⟩

#print axioms collapse_iff
#print axioms test_preserves
#print axioms retention

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

