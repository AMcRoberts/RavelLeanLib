import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceContinuity
import research.ExactSurvivalReadings
import research.CausalCylinderSourceUltraviolet

/-! Test the modular profile against the native Wilson realization.
The finite position indexes probes. Real time remains the variable of
the original spectral measure. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram ATG PointCounts
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime Connected
open Foundations.Substitutions.YangMills.Spectral (Motion testMove)
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical InnerProductSpace
noncomputable section

variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

local notation "P" => globalProfile M bad
local notation "L" => Places.integralLevel ℚ
local instance levelSheets (b : FiniteG) : Fintype (Sheets L b) :=
  @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ b)

/-- Each Hecke correspondence acts on the probes with exactly the
point-count eigenvalue, at every incoming position. -/
theorem profile_action (i : Test bad) (b : FiniteG) :
    ∑ j, P (b * stepAt L (heckeElement ℚ 1 bad i) j) =
      PointCounts.target M bad i * P b := by
  rw [step_eq_move L (heckeElement ℚ 1 bad) P i b]
  exact (globalProfile_finiteProfile M bad).2.2 i b

section Probe
variable {H : HilbertSpace} {T : TranslationAction H} (D : Source.Probe T)

def tagged (b : FiniteG) : Source.Probe T where
  vacuum := D.vacuum
  single := P b • D.single
  stable := D.stable
  centered f := by
    change ⟪D.vacuum,P b • D.single f⟫_ℂ = 0
    rw [inner_smul_right,D.centered,mul_zero]
  shift f p := by
    change P b • D.single _ = T.operator p (P b • D.single f)
    rw [D.shift,map_smul]
  total x hx off := by
    apply D.total x hx
    intro f
    have eq : ⟪x,P b • D.single f⟫_ℂ = 0 := off f
    rw [inner_smul_right] at eq
    exact (mul_eq_zero.mp eq).resolve_left (profile_ne_zero M bad b)

theorem probe_hecke (i : Test bad) (b : FiniteG) (f : TestFunction) :
    ∑ j, (tagged M bad D (b * stepAt L (heckeElement ℚ 1 bad i) j)).single f =
      PointCounts.target M bad i • (tagged M bad D b).single f := by
  change ∑ j, P (b * stepAt L (heckeElement ℚ 1 bad i) j) • D.single f =
      PointCounts.target M bad i • P b • D.single f
  rw [← Finset.sum_smul,profile_action,mul_smul]

theorem probe_pair (b d : FiniteG) (f k : TestFunction) :
    ⟪(tagged M bad D b).single f,(tagged M bad D d).single k⟫_ℂ =
      star (P b) * P d * ⟪D.single f,D.single k⟫_ℂ := by
  change ⟪P b • D.single f,P d • D.single k⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc]
  rfl

theorem probe_origin (f : TestFunction) : (tagged M bad D 1).single f = D.single f := by
  change P 1 • D.single f = _
  rw [globalProfile_one,one_smul]

end Probe

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F)

theorem time_continuous : ContinuousOn S.timeRead (Set.Ioi 0) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  apply ContinuousOn.congr (f := energyRead S.spectrum)
  · exact fun _ ht => (energyRead_continuous hn cut ht).continuousWithinAt
  exact fun t ht => read t ht

/-- Even an arbitrary, possibly discontinuous choice of a finite-adelic
position cannot make a countable scalar reading vary continuously on an
interval. This concerns direct pointwise substitution, not integration. -/
theorem countable_read_zero (D : Set ℝ) (small : D.Countable)
    (seen : ∀ᶠ t : ℝ in 𝓝[>] 0, S.timeRead t ∈ D) (c : ℝ) :
    UVRead (fun t => c^2 * S.timeRead t) 0 := by
  obtain ⟨u,hu,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp seen
  have pos : 0 < u := hu
  have image : S.timeRead '' Set.Ioo 0 u ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    exact all ht
  have cont := (time_continuous S).mono (show Set.Ioo 0 u ⊆ Set.Ioi 0 from fun _ h => h.1)
  have le {x y : ℝ} (hx : x ∈ Set.Ioo 0 u) (hy : y ∈ Set.Ioo 0 u) :
      S.timeRead y ≤ S.timeRead x := by
    have covers : Set.Ioo (S.timeRead x) (S.timeRead y) ⊆ D :=
      Set.Ioo_subset_Icc_self.trans ((isPreconnected_Ioo.intermediate_value hx hy cont).trans image)
    exact Cardinal.Real.Ioo_countable_iff.mp (small.mono covers)
  have mid : u/2 ∈ Set.Ioo (0:ℝ) u := ⟨half_pos pos,half_lt_self pos⟩
  have near : Set.Ioo (0:ℝ) u ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u,pos,Set.Subset.rfl⟩
  unfold UVRead
  apply (Source.constant_limit (c^2 * S.timeRead (u/2))).congr'
  filter_upwards [near] with t ht
  rw [le_antisymm (le ht mid) (le mid ht)]

theorem direct_profile_zero (read : ℂ → ℝ) (select : ℝ → FiniteG)
    (same : ∀ᶠ t : ℝ in 𝓝[>] 0, S.timeRead t = read (P (select t))) (c : ℝ) :
    UVRead (fun t => c^2 * S.timeRead t) 0 := by
  apply countable_read_zero S _ ((profile_range_countable M bad).image read) _ c
  exact same.mono fun t eq => ⟨_,⟨select t,rfl⟩,eq.symm⟩

theorem calibrated_needs_time (hg : g.IsSimple) (read : ℂ → ℝ) (select : ℝ → FiniteG)
    (same : ∀ᶠ t : ℝ in 𝓝[>] 0, S.timeRead t = read (P (select t))) :
    ∀ c, ¬ S.Calibrated c := by
  intro c cal
  exact (Wick.amplitude_positive hg).ne (tendsto_nhds_unique
    (direct_profile_zero M bad S read select same c) cal.2)

section Native
variable {S : Row g s m o hm F} {A₀ : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A₀) W S row base rows}
    (B : Action (grid g s) A₀ K) (Q : Translation B)

theorem native_continuous (hg : g.IsSimple) (hs : 0 < s) (f : TestFunction) :
    Continuous (fun p : FiniteG × Motion =>
      (tagged M bad (Source.probeData B Q hg hs) p.1).single (testMove p.2 f)) := by
  exact ((profile_locally_constant M bad).continuous.comp continuous_fst).smul
    ((Source.continuous_letter B Q hg hs f).comp continuous_snd)

end Native

#print axioms profile_action
#print axioms probe_hecke
#print axioms probe_pair
#print axioms native_continuous
#print axioms calibrated_needs_time
end
end Foundations.Logic.Survival.ExactWilson.Modular
