import research.CausalCylinderSourceJoint

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected
open scoped Classical InnerProductSpace ENNReal
noncomputable section

section Projection
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (G : GridAction V)

def remainder (x : V) := x - (continuousPart G x).val

theorem orth (x : V) (y : sector G) : ⟪y.val,remainder G x⟫_ℂ = 0 := by
  rw [remainder,inner_sub_right]
  apply sub_eq_zero.mpr
  exact (ContinuousLinearMap.adjoint_inner_right
    (sector G).subtypeₗᵢ.toContinuousLinearMap y x).symm

theorem exact_split (x : V) :
    (continuousPart G x).val + remainder G x = x := add_sub_cancel _ _

theorem full_iff (x : V) : remainder G x = 0 ↔ x ∈ sector G := by
  constructor
  · intro h
    have e := exact_split G x
    rw [h,add_zero] at e
    exact e ▸ (continuousPart G x).property
  intro mem
  have hr : remainder G x ∈ sector G :=
    (sector G).sub_mem mem (continuousPart G x).property
  exact inner_self_eq_zero.mp (orth G x ⟨_,hr⟩)

omit [CompleteSpace V] in
theorem pythagoras (x y z : V) (h : ⟪x,y⟫_ℂ = 0) (e : x+y=z) :
    ‖x‖^2 + ‖y‖^2 = ‖z‖^2 := by
  rw [← e,sq,sq,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h]

end Projection

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "E" => CrossTime.sectorSpace B
local notation "G" => native B Q
local notation "R" => SpaceTime.translations G
local notation "D" => dynamics R
variable (hg : g.IsSimple) (hs : 0 < slope) {s : Set ℝ}

include hs in
theorem split_bands (x : E) (h : MeasurableSet s) :
    ‖band B s (continuousPart G x).val‖^2 + ‖band B s (remainder G x)‖^2 =
    ‖band B s x‖^2 := by
  have eq : ⟪band B s (continuousPart G x).val,band B s (remainder G x)⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left,Energy.band_adjoint,
      ← ContinuousLinearMap.comp_apply,band_inter B hs h h,Set.inter_self]
    rw [← read_energy B Q hs h,orth]
  exact pythagoras (V := ↥E) _ _ _ eq
    ((map_add (band B s) _ _).symm.trans (congrArg (band B s) (exact_split G x)))

theorem weighted (h : MeasurableSet s) :
    ‖band B s (origin B hg hs)‖^2 = ∫ e in s, UV.inverseMass e ∂S.spectrum := by
  rw [origin,band_at B hs h,LinearIsometry.norm_map,UV.trace_norm_integral,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [Foundations.Substitutions.YangMills.Spectral.read S.spectrum h
    (seed (S := S) hg hs), UV.source_ae (UV.critical_energy hg hs S.pair.axial S.pair.spectral)]
    with e eq live
  rw [eq]
  by_cases he : e ∈ s
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem he,seed,live,UV.kernelFour_norm]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem he,norm_zero,zero_pow (by decide : 2 ≠ 0)]

def marginal : Measure ℝ :=
  (Frequency.law D (vector B Q hg hs)).map time

instance marginalFinite : IsFiniteMeasure (marginal B Q hg hs) := by
  unfold marginal
  infer_instance

theorem measured_band (h : MeasurableSet s) (nz : 0 ∉ s) :
    (marginal B Q hg hs).real s = ‖band B s (continuousPart G (origin B hg hs)).val‖^2 := by
  rw [marginal,Measure.real,Measure.map_apply Energy.time_measurable h]
  have eq := Frequency.original_bands B Q hs (continuousPart G (origin B hg hs)) 0 h nz
  exact congrArg ENNReal.toReal eq |>.trans (by
    rw [Energy.law_apply B hs _ h,ENNReal.toReal_ofReal (sq_nonneg _)])

theorem balance (h : MeasurableSet s) (nz : 0 ∉ s) :
    (marginal B Q hg hs).real s + ‖band B s (remainder G (origin B hg hs))‖^2 =
      ∫ e in s, UV.inverseMass e ∂S.spectrum := by
  rw [measured_band B Q hg hs h nz,split_bands B Q hs _ h,weighted B hg hs h]

theorem exact_iff (h : MeasurableSet s) (nz : 0 ∉ s) :
    (marginal B Q hg hs).real s = (∫ e in s, UV.inverseMass e ∂S.spectrum) ↔
      band B s (remainder G (origin B hg hs)) = 0 := by
  rw [← balance B Q hg hs h nz,eq_comm,add_eq_left,sq_eq_zero_iff,norm_eq_zero]

#print axioms balance
#print axioms exact_iff

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source

