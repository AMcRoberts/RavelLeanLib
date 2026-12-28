import research.CausalCylinderJointPVM
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
open Connected
noncomputable section
section General
variable {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier)

theorem atom_invariant (a : Spacetime) :
    T.operator a (cut T {0} x) = cut T {0} x := by
  rw [cut_at,resolve,← embed_shift]
  apply congrArg
  let f := projection (law T x) {0} (S.base (law T x))
  change Foundations.Substitutions.YangMills.Spectral.move (law T x) a f = f
  apply Lp.ext
  filter_upwards [move_ae (law T x) a f,
    read (law T x) (measurableSet_singleton 0) (S.base (law T x))] with p h k
  change f p = _ at k
  rw [h,k]
  by_cases hp : p = 0
  · subst p
    simp [wave]
  simp [hp]

theorem invariant_atom (fixed : ∀ a, T.operator a x = x) : cut T {0} x = x := by
  have unchanged (a : Spacetime) :
      translation (law T x) a (S.base (law T x)) = S.base (law T x) :=
    (embed T x).injective ((embed_char T x a).trans ((fixed a).trans (embed_base T x).symm))
  have eq : projection (law T x) {0} (S.base (law T x)) = S.base (law T x) := by
    apply Lp.ext
    filter_upwards [fixed_origin (law T x) _ unchanged,
      read (law T x) (measurableSet_singleton 0) (S.base (law T x))] with p h k
    rw [k]
    by_cases hp : p = 0
    · simp [hp]
    simp [hp,h hp]
  rw [cut_at,resolve,eq,embed_base]

theorem vacuum_projection (z : (Connected.space T).carrier) :
    (joint (dynamics T)).projection {0} z = z.fst • unitWord T := by
  obtain ⟨c,h⟩ := Connected.unique T _ (atom_invariant (dynamics T) z)
  have val := symmetric (dynamics T) z (unitWord T) {0}
  change ⟪unitWord T,cut (dynamics T) {0} z⟫_ℂ =
    ⟪cut (dynamics T) {0} (unitWord T),z⟫_ℂ at val
  rw [invariant_atom _ _ (invariant T),← h,inner_smul_right,
    inner_self_eq_norm_sq_to_K,unit_norm] at val
  have coeff : ⟪unitWord T,z⟫_ℂ = z.fst := by
    change ⟪(1:ℂ),z.fst⟫_ℂ + ⟪(0:↥(constants T)ᗮ),z.snd⟫_ℂ = _
    simp [RCLike.inner_apply]
  rw [coeff] at val
  have eq : c = z.fst := by simpa using val
  exact h.symm.trans (congrArg (fun w => w • unitWord T) eq)

theorem vacuum_law :
    (joint (dynamics T)).diagonal (unitWord T) = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext a
  change charFun (law (dynamics T) _) a = _
  rw [representation,invariant,inner_self_eq_norm_sq_to_K,unit_norm,charFun_dirac]
  simp

theorem vanishes {s : Set Spacetime} (h : MeasurableSet s)
    (zero : ∀ v, law T v s = 0) : (joint T).projection s = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let P := (joint T).projection s
  have idem : P.comp P = P :=
    ((joint T).intersection h h).trans (congrArg (joint T).projection (Set.inter_self s))
  have adj : P.adjoint = P := (joint T).selfAdjoint h
  have off : ⟪v,P v⟫_ℂ = 0 := by
    have r := (joint T).diagonalIdentity h v
    change ((law T v).real s : ℂ) = ⟪v,P v⟫_ℂ at r
    rw [← r,Measure.real,zero,ENNReal.toReal_zero,Complex.ofReal_zero]
  have inner := ContinuousLinearMap.adjoint_inner_right P v (P v)
  rw [adj,← ContinuousLinearMap.comp_apply,idem,off] at inner
  exact inner_self_eq_zero.mp inner.symm
end General

open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "R" => translations (native B Q)
local notation "D" => dynamics R
variable (hs : 0 < slope)

theorem native_marginal (x : (Connected.space R).carrier) :
    ((joint D).diagonal x).map YangMills.time = spectrumLaw B Q hs x := by
  apply Measure.ext_of_charFun
  funext t
  rw [Energy.axis_char,spectrumAxis]
  exact representation D x _

include hs in
theorem no_negative :
    (joint D).projection (YangMills.time ⁻¹' Set.Iio 0) = 0 := by
  apply vanishes _ (Energy.time_measurable measurableSet_Iio)
  intro v
  change (joint D).diagonal v _ = 0
  rw [← Measure.map_apply Energy.time_measurable measurableSet_Iio,native_marginal B Q hs,
    spectrumPositive]

include hs in
theorem original_bands (x : sector (native B Q)) (c : ℂ)
    {s : Set ℝ} (h : MeasurableSet s) (zero : 0 ∉ s) :
    (joint D).diagonal (SpaceTime.insert R x c) (YangMills.time ⁻¹' s) =
      Energy.law B hs x.val s := by
  rw [← Measure.map_apply Energy.time_measurable h,native_marginal B Q hs,
    preserved_bands B Q hs h zero]

#print axioms vacuum_projection
#print axioms vacuum_law
#print axioms no_negative
#print axioms original_bands

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

