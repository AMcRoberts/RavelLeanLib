import research.WilsonMomentum

/-! Realize the translation representation on a single scalar spectral
space from the measured Wilson history. The vacuum occupies the origin. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime LocalHull
open MeasureTheory Filter Topology _root_.YangMills
open Foundations.Substitutions.YangMills.Spectral (translation projection)
open scoped Classical InnerProductSpace ENNReal
noncomputable section

section Cyclic
open SpaceTime.Frequency

variable {H : HilbertSpace} (T : TranslationAction H) (vac v : H.carrier)

private theorem onto (atZero : (joint T).projection {0} (vac + v) = vac)
    (cyc : ∀ x, ⟪x,vac⟫_ℂ = 0 → (∀ t, ⟪x,T.operator t v⟫_ℂ = 0) → x = 0) :
    Function.Surjective (embed T (vac + v)) := by
  let z := vac + v
  let J := embed T z
  let V := LinearMap.range J.toLinearMap
  have member : vac ∈ V := by
    refine ⟨projection (law T z) {0} (S.base (law T z)),?_⟩
    change embed T z _ = _
    rw [← cut_embed T z (measurableSet_singleton _),embed_base]
    exact atZero
  have other : v ∈ V := by
    have h : z ∈ V := ⟨_,embed_base T z⟩
    exact (add_sub_cancel_left vac v) ▸ (V.sub_mem h member : vac + v - vac ∈ V)
  have orbit (a : Spacetime) : T.operator a v ∈ V := by
    obtain ⟨f,eq⟩ := other
    exact ⟨translation (law T z) a f,(embed_shift T z a f).trans (congrArg (T.operator a) eq)⟩
  have closed : IsClosed (V : Set H.carrier) := J.isometry.isClosedEmbedding.isClosed_range
  let : CompleteSpace V := closed.completeSpace_coe
  let : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have all : V = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have h := (V.mem_orthogonal' _).mp hx
    exact cyc x (h _ member) (fun a => h _ (orbit a))
  intro y
  change y ∈ V
  rw [all]
  trivial

open Foundations.Substitutions.YangMills.Spectral (move_ae wave)

private theorem test_pair (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : Spacetime)
    (f : TestFunction) :
    ⟪translation μ a (S.base μ),Source.packet μ f⟫_ℂ =
      ∫ p, ⟪wave a p,Source.weight p * Source.transform f p⟫_ℂ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [move_ae μ a (S.base μ),S.base_ae μ,Source.packet_ae μ f] with p shift one packet
  change ⟪Foundations.Substitutions.YangMills.Spectral.move μ a (S.base μ) p,_⟫_ℂ = _
  rw [shift,one,mul_one,packet]

private theorem cut_pair (μ : Measure Spacetime) [IsFiniteMeasure μ] (a : Spacetime)
    (f : TestFunction) :
    ⟪translation μ a (S.base μ),projection μ {0}ᶜ (Source.packet μ f)⟫_ℂ =
      ∫ p, ⟪wave a p,Source.weight p * Source.transform f p⟫_ℂ ∂offOrigin μ := by
  have h := (measurableSet_singleton (0:Spacetime)).compl
  rw [MeasureTheory.L2.inner_def,offOrigin,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [move_ae μ a (S.base μ),S.base_ae μ,Source.packet_ae μ f,
    Foundations.Substitutions.YangMills.Spectral.read μ h (Source.packet μ f)]
    with p shift one packet cut
  change ⟪Foundations.Substitutions.YangMills.Spectral.move μ a (S.base μ) p,_⟫_ℂ = _
  rw [shift,one,mul_one,cut]
  by_cases m : p ∈ ({0}ᶜ : Set Spacetime)
  · rw [Set.indicator_of_mem m,Set.indicator_of_mem m,packet]
  · rw [Set.indicator_of_notMem m,Set.indicator_of_notMem m,inner_zero_right]

private theorem tests (fixed : ∀ t, T.operator t vac = vac)
    (center : ∀ f, ⟪vac,Source.smear T v f⟫_ℂ = 0)
    (restrict : offOrigin (law T (vac+v)) = law T v)
    (full : Function.Surjective (embed T (vac+v))) (f : TestFunction) :
    let μ := law T (vac+v)
    embed T (vac+v) (projection μ {0}ᶜ (Source.packet μ f)) = Source.smear T v f := by
  intro μ
  let J := embed T (vac+v)
  obtain ⟨w,hw⟩ := full (Source.smear T v f)
  rw [← hw]
  apply congrArg J
  apply ext_inner_left ℂ
  intro y
  have dense : DenseRange (Finsupp.linearCombination ℂ (S.characters μ)) := S.dense _
  refine dense.induction_on (p := fun u =>
    ⟪u,projection μ {0}ᶜ (Source.packet μ f)⟫_ℂ = ⟪u,w⟫_ℂ) y
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro c
  rw [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_smul_left,S.characters,cut_pair,restrict,← test_pair]
  apply congrArg (starRingEnd ℂ (c i) * ·)
  rw [← J.inner_map_map _ w]
  unfold J
  rw [hw,embed_char,map_add,fixed,inner_add_left,center,zero_add]
  exact ((embed T v).inner_map_map _ _).symm.trans
    (congrArg (fun u => ⟪u,Source.smear T v f⟫_ℂ) (embed_char T v _))

/-- The cyclic representation respects each spectral projection
including the atom that recovers the vacuum. -/
def SpectralSpace (μ : Measure Spacetime) :=
  ∃ _fin : IsFiniteMeasure μ, ∃! J : S.Model μ ≃ₗᵢ[ℂ] H.carrier,
    J (S.base μ) = vac + v ∧
    J (projection μ {0} (S.base μ)) = vac ∧
    (∀ f : TestFunction, J (projection μ {0}ᶜ (Source.packet μ f)) = Source.smear T v f) ∧
    (∀ t f, J (translation μ t f) = T.operator t (J f)) ∧
    ∀ u : Set Spacetime, MeasurableSet u → ∀ f,
      J (projection μ u f) = (joint T).projection u (J f)

private theorem spectral (atZero : (joint T).projection {0} (vac + v) = vac)
    (fixed : ∀ t, T.operator t vac = vac) (center : ∀ f, ⟪vac,Source.smear T v f⟫_ℂ = 0)
    (restrict : offOrigin (law T (vac+v)) = law T v)
    (cyc : ∀ x, ⟪x,vac⟫_ℂ = 0 → (∀ t, ⟪x,T.operator t v⟫_ℂ = 0) → x = 0) :
    SpectralSpace T vac v (law T (vac+v)) := by
  let z := vac+v
  let J := LinearIsometryEquiv.ofSurjective (embed T z) (onto T vac v atZero cyc)
  refine ⟨finite_law T z,J,⟨embed_base T z,?_,tests T vac v fixed center restrict (onto T vac v atZero cyc),embed_shift T z,fun u hu f => ?_⟩,?_⟩
  · change embed T z _ = _
    rw [← cut_embed T z (measurableSet_singleton _),embed_base]
    exact atZero
  · exact (cut_embed T z hu f).symm

  · rintro U ⟨base,_,_,move,_⟩
    have same (i : ℕ) : U (S.characters (law T z) i) = J (S.characters (law T z) i) := by
      rw [S.characters,move,base]
      exact (embed_char T z _).symm
    have dense : DenseRange (Finsupp.linearCombination ℂ (S.characters (law T z))) := S.dense _
    ext x
    refine dense.induction_on (p := fun y => U y = J y) x
      (isClosed_eq U.continuous J.continuous) ?_
    intro a
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,same]

end Cyclic

section Native
open SpaceTime.Connected
private theorem split_vacuum {H : HilbertSpace} (R : TranslationAction H) (x : H.carrier) :
    Frequency.law (dynamics R) (unitWord R + SpaceTime.insert R x 0) =
      Measure.dirac 0 + Frequency.law (dynamics R) (SpaceTime.insert R x 0) := by
  apply Measure.ext_of_charFun
  funext t
  rw [Frequency.S.char_sum,Frequency.representation,Frequency.representation,
    map_add,invariant,inner_add_left,inner_add_right,inner_add_right,
    inner_self_eq_norm_sq_to_K,unit_norm,charFun_dirac]
  have right : ⟪unitWord R,(dynamics R).operator t (SpaceTime.insert R x 0)⟫_ℂ = 0 := by
    rw [Source.excitation_pair]
    exact inner_zero_left _
  have left : ⟪SpaceTime.insert R x 0,unitWord R⟫_ℂ = 0 := by
    change ⟪(0:ℂ),(1:ℂ)⟫_ℂ + ⟪_,(0 : ↥(constants R)ᗮ)⟫_ℂ = 0
    rw [inner_zero_left,inner_zero_right,zero_add]
  rw [right,left,add_zero,zero_add]
  simp

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < s)

local notation "R" => SpaceTime.translations (native B Q)
local notation "T" => Connected.dynamics R
local notation "vac" => Connected.unitWord R
local notation "v" => Source.vector B Q hg hs

def CanonicalSpace (b : Thread (Fine.forgetGrid g s)) :=
  ∃! x, JointRead b m o x ∧
    (∀ l r : ℕ → ℕ, Tendsto l atTop atTop → Tendsto r atTop atTop →
      ∀ y, JointRead b (m ∘ l) (o ∘ r) y ↔ y = x) ∧
    SpectralSpace T vac v (Measure.dirac 0 + offOrigin x.2)

theorem canonical_space (b : Thread (Fine.forgetGrid g s)) :
    CanonicalSpace B Q hg hs b := by
  let y := ((Tangent.visible B Q hg hs + Tangent.fixed B Q hg hs,Tangent.hidden B Q hg hs),
    projectedLaw B Q hg hs)
  have data : JointRead b m o y := by
    refine ⟨native_samples B Q hg hs b,?_⟩
    dsimp only [y]
    rw [Tangent.partition B Q hg hs]
    exact momentum_read B Q hg hs b
  refine ⟨y,⟨data,?_,?_⟩,fun z hz => joint_unique hz.1 data⟩
  · intro l r hl hr z
    have next := refine_read data hl hr
    exact ⟨fun h => joint_unique h next,fun eq => eq.symm ▸ next⟩
  dsimp only [y]
  rw [connected_law,Source.vector,← split_vacuum]
  apply spectral
  · rw [Frequency.vacuum_projection]
    change ((1:ℂ)+0) • vac = vac
    rw [add_zero,one_smul]
  · exact Connected.invariant R
  · exact Source.centered B Q hg hs
  · rw [split_vacuum,offOrigin,Measure.restrict_add,Measure.restrict_eq_zero.mpr
      (show (Measure.dirac (0:Spacetime)) ({0}ᶜ : Set Spacetime) = 0 by
        rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
        exact Set.indicator_of_notMem (show (0:Spacetime) ∉ ({0}ᶜ : Set Spacetime) from fun h => h rfl) _),zero_add]
    have eq := Measure.restrict_add_restrict_compl (μ := Frequency.law T v) (measurableSet_singleton 0)
    rw [Measure.restrict_eq_zero.mpr (source_origin_null B Q hg hs),zero_add] at eq
    exact eq
  · exact Source.cyclic B Q hg hs

end Native
end
end Foundations.Logic.Survival.ExactWilson.Modular

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.canonical_space
