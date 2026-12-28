import research.CausalCylinderNativePVM
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal InnerProductSpace
noncomputable section

section General
variable {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier)

theorem measure_covariance (U : H.carrier →ₗᵢ[ℂ] H.carrier)
    (A : Spacetime →L[ℝ] Spacetime)
    (move : ∀ a z, T.operator a (U z) = U (T.operator (A a) z)) :
    law T (U x) = (law T x).map A.adjoint := by
  apply Measure.ext_of_charFun
  funext a
  have char : charFun ((law T x).map A.adjoint) a = charFun (law T x) (A a) := by
    rw [charFun_apply,charFun_apply,integral_map A.adjoint.continuous.measurable.aemeasurable
      (by fun_prop)]
    exact integral_congr_ae (Eventually.of_forall fun p =>
      congrArg (fun z : ℝ => Complex.exp ((z:ℂ) * Complex.I))
        (ContinuousLinearMap.adjoint_inner_left A a p))
  rw [char,representation,representation,move,U.inner_map_map]

theorem projection_norm (P : EnergyMomentumMeasure H) {s : Set Spacetime}
    (h : MeasurableSet s) :
    ‖P.projection s x‖^2 = (P.diagonal x).real s := by
  have a := ContinuousLinearMap.adjoint_inner_right (P.projection s) x (P.projection s x)
  rw [P.selfAdjoint h,← ContinuousLinearMap.comp_apply,P.intersection h h,Set.inter_self,
    ← P.diagonalIdentity h,inner_self_eq_norm_sq_to_K] at a
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans a.symm)

theorem projection_unique (P R : EnergyMomentumMeasure H)
    {s t : Set Spacetime} (h : MeasurableSet s) (k : MeasurableSet t)
    (U : H.carrier →ₗᵢ[ℂ] H.carrier)
    (same : ∀ z, P.diagonal (U z) s = R.diagonal z t) :
    P.projection s (U x) = U (R.projection t x) := by
  have norm (z : H.carrier) : ‖P.projection s (U z)‖^2 = ‖R.projection t z‖^2 := by
    rw [projection_norm _ _ h,projection_norm _ _ k,Measure.real,Measure.real,same]
  have idem : R.projection t (R.projection t x) = R.projection t x := by
    rw [← ContinuousLinearMap.comp_apply,R.intersection k k,Set.inter_self]
  have fixed : P.projection s (U (R.projection t x)) = U (R.projection t x) := by
    have z : ‖U (R.projection t x) - P.projection s (U (R.projection t x))‖^2 = 0 := by
      rw [@norm_sub_sq ℂ _ _ _,← P.diagonalIdentity h,← projection_norm _ _ h,
        norm,idem,U.norm_map]
      have re (r : ℝ) : RCLike.re (r : ℂ) = r := rfl
      rw [re]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
  have zero := norm (x - R.projection t x)
  rw [map_sub (R.projection t),idem,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at zero
  have nv := norm_eq_zero.mp (sq_eq_zero_iff.mp zero)
  rw [map_sub,map_sub,fixed] at nv
  exact sub_eq_zero.mp nv

theorem projection_covariance (U : H.carrier →ₗᵢ[ℂ] H.carrier)
    (A : Spacetime →L[ℝ] Spacetime)
    (move : ∀ a z, T.operator a (U z) = U (T.operator (A a) z))
    {s : Set Spacetime} (h : MeasurableSet s) :
    (joint T).projection s (U x) = U ((joint T).projection (A.adjoint ⁻¹' s) x) := by
  refine projection_unique x (joint T) (joint T) h (A.adjoint.continuous.measurable h) U ?_
  intro z
  exact (congrArg (fun m : Measure Spacetime => m s) (measure_covariance T z U A move)).trans
    (Measure.map_apply A.adjoint.continuous.measurable h)

theorem translations_preserve (a : Spacetime) (s : Set Spacetime) :
    (joint T).diagonal (T.operator a x) s = (joint T).diagonal x s := by
  have eq : law T (T.operator a x) = law T x := by
    apply Measure.ext_of_charFun
    funext b
    rw [representation,representation,← ContinuousLinearMap.comp_apply,T.add,add_comm b a,
      ← T.add,ContinuousLinearMap.comp_apply]
    exact (Connected.shiftIso T a).inner_map_map _ _
  exact congrArg (fun m : Measure Spacetime => m s) eq

theorem translations_commute (a : Spacetime) {s : Set Spacetime} (h : MeasurableSet s) :
    (joint T).projection s (T.operator a x) = T.operator a ((joint T).projection s x) :=
  projection_unique x (joint T) (joint T) h h (Connected.shiftIso T a)
    (fun z => translations_preserve T z a s)

variable {L : FieldLabels} (P : PoincareAction H L)
    (compat : ∀ a, P.onStates (P.pureTranslation a) = T.operator a)
    (g : P.Symmetry)

def inverseFrame := ((P.coordinates g).1.val⁻¹).val

theorem coordinate_move (a : Spacetime) :
    P.pureTranslation a * g = g * P.pureTranslation (inverseFrame P g a) := by
  apply P.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(P.productCoordinates _ _).1,(P.productCoordinates _ _).1,
      (P.translationCoordinates _).1,(P.translationCoordinates _).1,one_mul,mul_one]
  rw [(P.productCoordinates _ _).2,(P.productCoordinates _ _).2,
    (P.translationCoordinates _).1,(P.translationCoordinates _).2,(P.translationCoordinates _).2]
  have id : (P.coordinates g).1.val.val (inverseFrame P g a) = a :=
    DFunLike.congr_fun (P.coordinates g).1.val.val_inv a
  rw [id]
  exact add_comm _ _

def symmetry : H.carrier →ₗᵢ[ℂ] H.carrier where
  toLinearMap := (P.onStates g).toLinearMap
  norm_map' := P.unitary g

include compat in
theorem poincare_projection {s : Set Spacetime} (h : MeasurableSet s) :
    (joint T).projection s (P.onStates g x) =
      P.onStates g ((joint T).projection ((inverseFrame P g).adjoint ⁻¹' s) x) := by
  refine projection_covariance T x (symmetry P g) (inverseFrame P g) ?_ h
  intro a z
  change T.operator a (P.onStates g z) = P.onStates g (T.operator (inverseFrame P g a) z)
  rw [← compat,← compat,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply,
    ← P.composition,← P.composition,coordinate_move]


include compat in
theorem frame_zero (s : Set Spacetime) (h : MeasurableSet s)
    (zero : (joint T).projection s = 0) :
    (joint T).projection ((inverseFrame P g).adjoint ⁻¹' s) = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  have eq := poincare_projection T y P compat g h
  rw [zero,zero_apply] at eq
  apply (symmetry P g).injective
  rw [zero_apply,map_zero]
  exact eq.symm

theorem determined (U : EnergyMomentumMeasure H)
    (rep : ∀ v a, charFun (U.diagonal v) a = ⟪v,T.operator a v⟫_ℂ) :
    (∀ v, U.diagonal v = (joint T).diagonal v) ∧
    ∀ s, MeasurableSet s → U.projection s = (joint T).projection s := by
  have all (v : H.carrier) : U.diagonal v = (joint T).diagonal v :=
    Measure.ext_of_charFun (funext fun a => (rep v a).trans (representation T v a).symm)
  refine ⟨all,fun s h => ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  exact projection_unique y U (joint T) h h (LinearIsometry.id) (fun z =>
    congrArg (fun m : Measure Spacetime => m s) (all z))
end General

open Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime Connected

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "R" => translations (native B Q)
local notation "D" => dynamics R
variable (hs : 0 < slope)

include hs in
theorem all_frame_energy {L : FieldLabels} (P : PoincareAction (Connected.space R) L)
    (compat : ∀ a, P.onStates (P.pureTranslation a) = (D).operator a) (g : P.Symmetry) :
    (joint D).projection ((inverseFrame P g).adjoint ⁻¹' (YangMills.time ⁻¹' Set.Iio 0)) = 0 :=
  frame_zero D P compat g _ (Energy.time_measurable measurableSet_Iio) (no_negative B Q hs)

#print axioms determined
#print axioms poincare_projection
#print axioms translations_commute
#print axioms all_frame_energy

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

