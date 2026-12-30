import research.WilsonMeshSpectrum
import research.CausalCylinderMomentumTransport

/-! The vacuum and the translated Wilson source detect the null sets of
the native joint spectral measure. On energy bands the retained measure
of the signed Wilson samples gives the same test away from zero. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime LocalHull
open MeasureTheory _root_.YangMills
open scoped Classical InnerProductSpace ENNReal
noncomputable section

private theorem projector_test {H : HilbertSpace} (T : TranslationAction H)
    (x : H.carrier) {u : Set Spacetime} (hu : MeasurableSet u) :
    (Frequency.joint T).projection u x = 0 ↔ (Frequency.joint T).diagonal x u = 0 := by
  have fin : (Frequency.joint T).diagonal x u ≠ ∞ := measure_ne_top (Frequency.law T x) u
  rw [← measureReal_eq_zero_iff fin,← Frequency.projection_norm x _ hu,
    sq_eq_zero_iff,norm_eq_zero]

private theorem cut_orth {H : HilbertSpace} (T : TranslationAction H) {u : Set Spacetime}
    (hu : MeasurableSet u) (x y : H.carrier) (hy : (Frequency.joint T).projection u y = 0) :
    ⟪(Frequency.joint T).projection u x,y⟫_ℂ = 0 := by
  have e := ContinuousLinearMap.adjoint_inner_left ((Frequency.joint T).projection u) y x
  rw [(Frequency.joint T).selfAdjoint hu,hy,inner_zero_right] at e
  exact e

private theorem restored_null (μ : Measure ℝ) (u : Set ℝ) :
    Source.restore μ u = 0 ↔ μ u = 0 := by
  let w := fun e : ℝ => ENNReal.ofReal ((1+|e|)^8)
  have meas : Measurable w := by unfold w; fun_prop
  have nz : ∀ᵐ e ∂μ, w e ≠ 0 :=
    Filter.Eventually.of_forall fun _ => (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact ⟨fun h => withDensity_absolutelyContinuous' meas.aemeasurable nz h,
    fun h => withDensity_absolutelyContinuous μ w h⟩

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < s)

local notation "R" => SpaceTime.translations (native B Q)
local notation "D" => Connected.dynamics R
local notation "P" => Frequency.joint D
local notation "v" => Source.vector B Q hg hs

/-- The connected source has no vacuum atom in four-momentum space. -/
theorem source_origin_null : Frequency.law D v {0} = 0 := by
  apply (projector_test D v (measurableSet_singleton 0)).mp
  rw [Frequency.vacuum_projection]
  exact zero_smul ℂ (Connected.unitWord R)

/-- A momentum cut annihilates every state exactly when it misses the
vacuum and has zero measure for the one native Wilson source. -/
theorem momentum_support {u : Set Spacetime} (hu : MeasurableSet u) :
    (P).projection u = 0 ↔ 0 ∉ u ∧ Frequency.law D v u = 0 := by
  have vacuum : (P).projection u (Connected.unitWord R) = 0 ↔ 0 ∉ u := by
    rw [projector_test D _ hu,Frequency.vacuum_law,Measure.dirac_apply' _ hu]
    by_cases hz : 0 ∈ u
    · rw [Set.indicator_of_mem hz,Pi.one_apply]
      exact iff_of_false one_ne_zero (fun h => h hz)
    rw [Set.indicator_of_notMem hz]
    exact iff_of_true rfl hz
  constructor
  · intro h
    exact ⟨vacuum.mp (DFunLike.congr_fun h _),
      (projector_test D v hu).mp (DFunLike.congr_fun h _)⟩
  rintro ⟨hz,empty⟩
  have kill := (projector_test D v hu).mpr empty
  apply ContinuousLinearMap.ext
  intro x
  have orth := cut_orth D hu x
  apply Source.cyclic B Q hg hs _ (orth _ (vacuum.mpr hz))
  intro a
  apply orth
  rw [Frequency.translations_commute D v a hu,kill,map_zero]

variable {b : Thread (Fine.forgetGrid g s)} {ρ τ : Measure ℝ}

include hg hs in
/-- The sampled retained measure tests the entire energy projection,
with the vacuum at the origin accounted for separately. -/
theorem sampled_bands (sample : Samples b m o ρ τ) {u : Set ℝ} (hu : MeasurableSet u) :
    (P).projection (time ⁻¹' u) = 0 ↔ 0 ∉ u ∧ ρ u = 0 := by
  rw [momentum_support B Q hg hs (Energy.time_measurable hu)]
  change (0 ∉ u ∧ _) ↔ _
  refine and_congr_right fun hz => ?_
  have kept : ρ = Tangent.visible B Q hg hs + Tangent.fixed B Q hg hs :=
    (Prod.mk.inj (samples_unique sample (native_samples B Q hg hs b))).1
  have fixed : Tangent.fixed B Q hg hs u = 0 := by
    apply (restored_null _ _).mpr
    rw [Source.zeroMode,Source.stationary_law,Measure.smul_apply,Measure.dirac_apply' _ hu,
      Set.indicator_of_notMem hz,smul_zero]
  rw [kept,Measure.add_apply,fixed,add_zero,Tangent.visible,restored_null,
    Source.marginal,Measure.map_apply Energy.time_measurable hu]

include hg hs in
/-- For every proposed gap the signed samples decide the open energy band. -/
theorem sampled_gap (sample : Samples b m o ρ τ) (δ : ℝ) :
    (P).projection (time ⁻¹' Set.Ioo 0 δ) = 0 ↔ ρ (Set.Ioo 0 δ) = 0 :=
  (sampled_bands B Q hg hs sample measurableSet_Ioo).trans
    (and_iff_right (fun h => lt_irrefl (0:ℝ) h.1))

end
end Foundations.Logic.Survival.ExactWilson.Modular

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.source_origin_null
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.momentum_support
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.sampled_bands
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.sampled_gap
