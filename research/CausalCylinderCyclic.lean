import research.CausalCylinderCrossLaw

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace S
open Foundations.Substitutions.YangMills.Spectral
variable (μ : Measure Spacetime) [IsFiniteMeasure μ]

def base : Model μ := (memLp_const (μ := μ) (p := 2) (1:ℂ)).toLp _

theorem base_ae : ∀ᵐ p ∂μ, base μ p = 1 :=
  (memLp_const (μ := μ) (p := 2) (1:ℂ)).coeFn_toLp

theorem base_law : Foundations.Substitutions.YangMills.Spectral.diagonal μ (base μ) = μ := by
  unfold Foundations.Substitutions.YangMills.Spectral.diagonal
  have h : (fun a => ENNReal.ofReal (‖base μ a‖^2)) =ᵐ[μ] (fun _ => 1) := by
    filter_upwards [base_ae μ] with p hp
    simp [hp]
  rw [withDensity_congr_ae h]
  exact withDensity_one (μ := μ)

def characters (i : ℕ) := translation μ (TopologicalSpace.denseSeq Spacetime i) (base μ)

theorem separates (x : Model μ) (h : ∀ i, ⟪x,characters μ i⟫_ℂ = 0) : x = 0 := by
  have all (a : Spacetime) : ⟪x,translation μ a (base μ)⟫_ℂ = 0 := by
    refine (TopologicalSpace.denseRange_denseSeq Spacetime).induction_on
      (p := fun b => ⟪x,translation μ b (base μ)⟫_ℂ = 0) a
      (isClosed_eq (continuous_const.inner (strong μ (base μ))) continuous_const) h
  have null {s : Set Spacetime} (hs : MeasurableSet s) :
      ⟪x,projection μ s (base μ)⟫_ℂ = 0 := by
    have matchZero (a : Spacetime) :
        ⟪x,translation μ a (base μ)⟫_ℂ = ⟪(0:Model μ),translation μ a (base μ)⟫_ℂ :=
      (all a).trans (inner_zero_left _).symm
    exact (transfer matchZero hs).trans (inner_zero_left _)
  have every (y : Model μ) : ⟪x,y⟫_ℂ = 0 := by
    refine Lp.induction ENNReal.ofNat_ne_top (fun z : Model μ => ⟪x,z⟫_ℂ = 0) ?_ ?_
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) y
    · intro c s hs fin
      have eq : indicatorConstLp 2 hs fin.ne c = c • projection μ s (base μ) := by
        apply Lp.ext
        filter_upwards [show ∀ᵐ p ∂μ, indicatorConstLp 2 hs fin.ne c p =
            s.indicator (fun _ => c) p from indicatorConstLp_coeFn,
          Lp.coeFn_smul c (projection μ s (base μ)),read μ hs (base μ),base_ae μ] with p hi hc hr hb
        rw [hi,hc,Pi.smul_apply,hr]
        by_cases m : p ∈ s <;> simp [m,hb]
      rw [Lp.simpleFunc.coe_indicatorConst,eq,inner_smul_right,null hs,mul_zero]
    intro f g hf hg _ u v
    rw [inner_add_right,u,v,add_zero]
  exact inner_self_eq_zero.mp (every x)

theorem dense :
    Dense (LinearMap.range (Finsupp.linearCombination ℂ (characters μ)) : Set (Model μ)) := by
  let R := LinearMap.range (Finsupp.linearCombination ℂ (characters μ))
  let D := R.topologicalClosure
  have : CompleteSpace D := R.isClosed_topologicalClosure.completeSpace_coe
  let : D.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace D
  have full : D = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply separates μ
    intro i
    apply (D.mem_orthogonal' _).mp hx
    apply R.le_topologicalClosure
    exact ⟨Finsupp.single i 1,by rw [Finsupp.linearCombination_single,one_smul]⟩
  intro x
  change x ∈ D
  rw [full]
  trivial

theorem fourier_base (a : Spacetime) :
    ⟪base μ,translation μ a (base μ)⟫_ℂ = charFun μ a := by
  rw [← Foundations.Substitutions.YangMills.Spectral.representation,base_law]

theorem model_inner (a b : Spacetime) :
    ⟪translation μ a (base μ),translation μ b (base μ)⟫_ℂ = charFun μ (b-a) := by
  let U : Model μ →ₗᵢ[ℂ] Model μ :=
    { toLinearMap := (translation μ a).toLinearMap
      norm_map' := move_norm μ a }
  have h := U.inner_map_map (base μ) (translation μ (b-a) (base μ))
  change ⟪translation μ a (base μ),translation μ a (translation μ (b-a) (base μ))⟫_ℂ = _ at h
  rw [← ContinuousLinearMap.comp_apply,translation_add,add_sub_cancel,fourier_base] at h
  exact h
end S

open Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open Foundations.Substitutions.YangMills.Spectral (translation translation_zero translation_add strong)
variable {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier)

theorem orbit_inner (a b : Spacetime) :
    ⟪T.operator a x,T.operator b x⟫_ℂ = charFun (law T x) (b-a) := by
  have h := (Connected.shiftIso T a).inner_map_map x (T.operator (b-a) x)
  change ⟪T.operator a x,T.operator a (T.operator (b-a) x)⟫_ℂ = _ at h
  rw [← ContinuousLinearMap.comp_apply,T.add,add_sub_cancel] at h
  exact h.trans (representation T x _).symm

local notation "M" => S.Model (law T x)
theorem cyclic_exists :
    ∃ J : M →ₗᵢ[ℂ] H.carrier, ∀ a, J (translation (law T x) a (S.base (law T x))) = T.operator a x := by
  let u := TopologicalSpace.denseSeq Spacetime
  obtain ⟨J,h⟩ := from_gram (S.characters (law T x)) (fun i => T.operator (u i) x)
    (S.dense _) (fun i j => (orbit_inner T x _ _).trans (S.model_inner _ _ _).symm)
  refine ⟨J,fun a => ?_⟩
  exact (TopologicalSpace.denseRange_denseSeq Spacetime).induction_on
    (p := fun b => J (translation (law T x) b (S.base (law T x))) = T.operator b x) a
    (isClosed_eq (J.continuous.comp (strong _ _)) (T.stronglyContinuous x)) h

def embed : M →ₗᵢ[ℂ] H.carrier := (cyclic_exists T x).choose

theorem embed_char (a : Spacetime) :
    embed T x (translation (law T x) a (S.base (law T x))) = T.operator a x :=
  (cyclic_exists T x).choose_spec a

theorem embed_base : embed T x (S.base (law T x)) = x := by
  have h := embed_char T x 0
  rw [translation_zero,T.identity] at h
  exact h

theorem embed_shift (a : Spacetime) (f : M) :
    embed T x (translation (law T x) a f) = T.operator a (embed T x f) := by
  have d : DenseRange (Finsupp.linearCombination ℂ (S.characters (law T x))) := S.dense _
  refine d.induction_on (p := fun z =>
    embed T x (translation (law T x) a z) = T.operator a (embed T x z)) f
    (isClosed_eq ((embed T x).continuous.comp (translation _ a).continuous)
      ((T.operator a).continuous.comp (embed T x).continuous)) ?_
  intro l
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [S.characters,← ContinuousLinearMap.comp_apply,translation_add,embed_char,embed_char,
    ← ContinuousLinearMap.comp_apply,T.add]

#print axioms S.dense
#print axioms embed_shift

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

