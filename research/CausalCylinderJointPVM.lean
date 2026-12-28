import research.CausalCylinderCyclic

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
noncomputable section

variable {H : HilbertSpace} (T : TranslationAction H)
variable (x y : H.carrier) {s t : Set Spacetime}

def resolve (s : Set Spacetime) (x : H.carrier) :=
  embed T x (projection (law T x) s (S.base (law T x)))

theorem shift_reverse (a : Spacetime) :
    ⟪y,T.operator a x⟫_ℂ = star ⟪x,T.operator (-a) y⟫_ℂ := by
  have h := (Connected.shiftIso T a).inner_map_map x (T.operator (-a) y)
  change ⟪T.operator a x,T.operator a (T.operator (-a) y)⟫_ℂ = _ at h
  rw [← ContinuousLinearMap.comp_apply,T.add,add_neg_cancel,T.identity,
    ContinuousLinearMap.id_apply] at h
  rw [← h]
  exact (inner_conj_symm _ _).symm

def pull (x : H.carrier) := (embed T x).toContinuousLinearMap.adjoint

theorem pull_inner (f : S.Model (law T x)) :
    ⟪pull T x y,f⟫_ℂ = ⟪y,embed T x f⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem transfer_cut (hs : MeasurableSet s) (f : S.Model (law T x)) :
    ⟪y,embed T x (projection (law T x) s f)⟫_ℂ =
      ⟪resolve T s y,embed T x f⟫_ℂ := by
  have eq (a : Spacetime) :
      ⟪pull T x y,translation (law T x) a f⟫_ℂ =
      ⟪S.base (law T y),translation (law T y) a (pull T y (embed T x f))⟫_ℂ := by
    rw [pull_inner,embed_shift,S.reverse (pull T y (embed T x f)),pull_inner,embed_char,
      shift_reverse]
  rw [← pull_inner,S.transfer eq hs,← ContinuousLinearMap.adjoint_inner_left,
    adjoint _ hs,resolve]
  exact ContinuousLinearMap.adjoint_inner_right (embed T y).toContinuousLinearMap _ _

theorem symmetric (s : Set Spacetime) :
    ⟪y,resolve T s x⟫_ℂ = ⟪resolve T s y,x⟫_ℂ := by
  by_cases h : MeasurableSet s
  · exact (transfer_cut T x y h _).trans (congrArg (fun z => ⟪resolve T s y,z⟫_ℂ) (embed_base T x))
  simp [resolve,projection,h]

theorem contraction (s : Set Spacetime) : ‖resolve T s x‖ ≤ ‖x‖ := by
  by_cases h : MeasurableSet s
  · rw [resolve,LinearIsometry.norm_map]
    have norm : ‖S.base (law T x)‖ = ‖x‖ :=
      ((embed T x).norm_map _).symm.trans (congrArg norm (embed_base T x))
    rw [← norm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [read _ h (S.base (law T x))] with a ha
    rw [ha]
    exact norm_indicator_le_norm_self _ _
  simp [resolve,projection,h]

def cut (s : Set Spacetime) : H.Operator :=
  let L : H.carrier →ₗ[ℂ] H.carrier :=
    { toFun := resolve T s
      map_add' := by
        intro a b
        apply ext_inner_left ℂ
        intro z
        rw [symmetric,inner_add_right,inner_add_right,symmetric T a,symmetric T b]
      map_smul' := by
        intro c a
        apply ext_inner_left ℂ
        intro z
        change ⟪z,resolve T s (c • a)⟫_ℂ = ⟪z,c • resolve T s a⟫_ℂ
        rw [symmetric,inner_smul_right,inner_smul_right,symmetric T a] }
  L.mkContinuous 1 (fun a => by rw [one_mul]; exact contraction T a s)

theorem cut_at (s : Set Spacetime) : cut T s x = resolve T s x := rfl

theorem cut_embed (hs : MeasurableSet s) (f : S.Model (law T x)) :
    cut T s (embed T x f) = embed T x (projection (law T x) s f) := by
  apply ext_inner_left ℂ
  intro z
  rw [cut_at,symmetric,transfer_cut T x z hs]

theorem cut_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (cut T s).comp (cut T t) = cut T (s ∩ t) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,cut_at T z t,resolve,cut_embed T z hs,
    ← ContinuousLinearMap.comp_apply,inter _ hs ht]
  rfl

def joint : EnergyMomentumMeasure H where
  projection := cut T
  empty := by
    apply ContinuousLinearMap.ext
    intro z
    rw [cut_at,resolve,empty]
    simp
  univ := by
    apply ContinuousLinearMap.ext
    intro z
    rw [cut_at,resolve,full,ContinuousLinearMap.id_apply,embed_base]
    rfl
  intersection := cut_inter T
  selfAdjoint := by
    intro u _
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,cut_at,cut_at,symmetric]
  countablyAdditive := by
    intro U meas dis z
    exact (additive (law T z) U meas dis (S.base (law T z))).map
      (embed T z).toContinuousLinearMap (embed T z).continuous
  diagonal := law T
  finite := finite_law T
  diagonalIdentity := by
    intro u hu z
    have h := diagonal_identity (law T z) hu (S.base (law T z))
    rw [S.base_law,← (embed T z).inner_map_map,embed_base] at h
    exact h

#print axioms joint

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

