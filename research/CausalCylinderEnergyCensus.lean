import research.CausalCylinderSharpSpectrum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverNative.UV (Physical)
open scoped Classical ENNReal
noncomputable section

open Set
open UV.Recut (radius radius_positive radius_small radius_anti)

def census (ρ : Measure ℝ) (n : ℕ) := zoomWeight (radius n) * ρ.real (Iic ((n:ℝ)+1))

theorem finite_below {ρ : Measure ℝ} (c : HasEnergyCutoffs ρ) (x : ℝ) :
    ρ (Iic x) ≠ ∞ := by
  have h : IntegrableOn (fun _ => (1:ℝ)) (Iic x) ρ :=
    (integrable_indicator_iff measurableSet_Iic).mp (below_integrable c x)
  exact ((integrableOn_const_iff (by simp)).mp h).resolve_left (by simp) |>.ne

theorem discrete {ρ : Measure ℝ} (c : HasEnergyCutoffs ρ) {b : ℝ} :
    Tendsto (count ρ) (𝓝[>] 0) (𝓝 b) ↔ Tendsto (census ρ) atTop (𝓝 b) := by
  have eq : census ρ = count ρ ∘ radius := by
    funext i
    rw [Function.comp_apply,count,census,radius,inv_inv]
  rw [eq]
  constructor
  · exact fun lim => lim.comp (tendsto_nhdsWithin_iff.mpr
      ⟨radius_small,Eventually.of_forall radius_positive⟩ : Tendsto radius atTop (𝓝[>] 0))
  intro lim
  exact short_distance_of_scales (fun s => ρ.real (Iic s⁻¹))
    (fun _ hx _ _ le => measureReal_mono (Iic_subset_Iic.mpr (inv_anti₀ hx le))
      (finite_below c _)) (fun _ _ => ENNReal.toReal_nonneg)
      radius radius_positive (fun i => radius_anti (Nat.le_succ i)) radius_small steps lim

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)

def visible := Source.restore (Source.marginal B Q hg hs)
def hidden := Source.restore (Source.unresolved B Q hg hs)
def fixed := Source.restore (Source.zeroMode B Q hg hs)

theorem partition : visible B Q hg hs + fixed B Q hg hs + hidden B Q hg hs = S.spectrum :=
  Source.spectrum B Q hg hs

theorem visible_le : visible B Q hg hs ≤ S.spectrum := by
  rw [← partition B Q hg hs]
  exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)

theorem hidden_le : hidden B Q hg hs ≤ S.spectrum := by
  rw [← partition B Q hg hs]
  exact Measure.le_add_left le_rfl

theorem census_split (n : ℕ) :
    census (visible B Q hg hs) n + census (fixed B Q hg hs) n + census (hidden B Q hg hs) n =
      census S.spectrum n := by
  let x := (n:ℝ)+1
  have h := finite_below B.E.cut x
  rw [← partition B Q hg hs] at h
  have below {x y : ℝ≥0∞} (le : x ≤ y) (fin : y ≠ ∞) : x ≠ ∞ := ne_top_of_le_ne_top fin le
  have pair := below (Measure.le_add_right le_rfl _) h
  have other := below (Measure.le_add_left le_rfl _) h
  have left := below (Measure.le_add_right le_rfl _) pair
  have right := below (Measure.le_add_left le_rfl _) pair
  rw [← partition B Q hg hs]
  unfold census
  rw [measureReal_add_apply pair other,measureReal_add_apply left right,mul_add,mul_add]

include B hg hs in
theorem sector_criterion {μ : Measure ℝ} (sub : μ ≤ S.spectrum) {a : ℝ} (ap : 0 < a) :
    UVRead (energyRead μ) a ↔ Tendsto (census μ) atTop (𝓝 (a/40320)) := by
  have c : HasEnergyCutoffs μ := fun t ht => (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have z := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  exact (sharp_iff c z ap (fun _ fine => component B hg hs fine sub)).trans (discrete c)

theorem price_iff {a : ℝ} (ap : 0 < a) :
    Tendsto (price S) atTop (𝓝 a) ↔
      Tendsto (census (visible B Q hg hs)) atTop (𝓝 (a/40320)) :=
  (direct B Q hs hg).trans (sector_criterion B hg hs (visible_le B Q hg hs) ap)

theorem calibration_iff {c : ℝ} (cp : 0 < c) :
    calibratedBy S c ↔
      Tendsto (census (visible B Q hg hs)) atTop (𝓝 (target g / c^2 / 40320)) := by
  rw [calibratedBy,and_iff_right cp]
  exact price_iff B Q hg hs (div_pos (Wick.amplitude_positive hg) (pow_pos cp 2))

#print axioms census_split
#print axioms calibration_iff

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

