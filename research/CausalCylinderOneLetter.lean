import research.CausalCylinderSourceTests

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open Foundations.Substitutions.YangMills.Spectral (testMove slide)
open scoped Classical InnerProductSpace ENNReal
noncomputable section
section General
variable {H : HilbertSpace} (U : TranslationAction H) (v : H.carrier)

def smear : TestFunction →L[ℂ] H.carrier :=
  (Frequency.embed U v).toContinuousLinearMap.comp (packet (Frequency.law U v))

theorem smear_shift (f : TestFunction) (a : Spacetime) :
    smear U v (testMove (slide a) f) = U.operator a (smear U v f) := by
  exact (congrArg (Frequency.embed U v) (packet_shift _ f a)).trans
    (Frequency.embed_shift U v a _)

theorem smear_pair (f k : TestFunction) :
    ⟪smear U v f,smear U v k⟫_ℂ =
      ∫ p, ⟪weight p * transform f p,weight p * transform k p⟫_ℂ ∂Frequency.law U v := by
  refine ((Frequency.embed U v).inner_map_map (packet _ f) (packet _ k)).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae (Frequency.law U v) f,packet_ae (Frequency.law U v) k]
    with p h j
  rw [h,j]

theorem smear_detects (positive : Frequency.law U v (time ⁻¹' Set.Iio 0) = 0)
    (x : H.carrier) (h : ∀ f, ⟪x,smear U v f⟫_ℂ = 0) (a : Spacetime) :
    ⟪x,U.operator a v⟫_ℂ = 0 := by
  have z : Frequency.pull U v x = 0 := by
    apply test_total _ positive
    intro f
    exact (Frequency.pull_inner U v x _).trans (h f)
  rw [← Frequency.embed_char,← Frequency.pull_inner,z,inner_zero_left]

theorem smear_centered (x : H.carrier) (fixed : ∀ a, U.operator a x = x)
    (empty : ⟪x,v⟫_ℂ = 0) (f : TestFunction) : ⟪x,smear U v f⟫_ℂ = 0 := by
  have z : Frequency.pull U v x = 0 := by
    apply Frequency.S.separates
    intro i
    rw [Frequency.S.characters,Frequency.pull_inner,Frequency.embed_char]
    let a := TopologicalSpace.denseSeq Spacetime i
    have e := (Connected.shiftIso U a).inner_map_map x v
    change ⟪U.operator a x,U.operator a v⟫_ℂ = _ at e
    rw [fixed] at e
    exact e.trans empty
  exact (Frequency.pull_inner U v x (packet _ f)).symm.trans (by rw [z,inner_zero_left])

theorem dense_of_total {I : Type} (w : I → H.carrier)
    (full : ∀ x, (∀ i, ⟪x,w i⟫_ℂ = 0) → x = 0) :
    DenseRange (Finsupp.linearCombination ℂ w) := by
  let F := LinearMap.range (Finsupp.linearCombination ℂ w)
  let D := F.topologicalClosure
  have : CompleteSpace D := F.isClosed_topologicalClosure.completeSpace_coe
  let : D.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace D
  have eq : D = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply full x
    intro i
    apply (D.mem_orthogonal' _).mp hx
    apply F.le_topologicalClosure
    exact ⟨Finsupp.single i 1,by rw [Finsupp.linearCombination_single,one_smul]⟩
  intro x
  change x ∈ D
  rw [eq]
  trivial
end General

open Connected

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B)


local notation "R" => SpaceTime.translations (native B Q)
local notation "D" => dynamics R
variable (hg : g.IsSimple) (hs : 0 < slope)

def letter := smear D (vector B Q hg hs)

private theorem unit_off {H : HilbertSpace} (U : TranslationAction H) (x : H.carrier) :
    ⟪unitWord U,SpaceTime.insert U x 0⟫_ℂ = 0 := by
  change ⟪(1:ℂ),0⟫_ℂ + ⟪(0:↥(constants U)ᗮ),fluctuation U x⟫_ℂ = 0
  rw [inner_zero_right,inner_zero_left,add_zero]

theorem centered (f : TestFunction) :
    ⟪unitWord R,letter B Q hg hs f⟫_ℂ = 0 := by
  apply smear_centered _ _ _ (Connected.invariant R)
  exact unit_off R _

theorem total (x : (space R).carrier)
    (empty : ⟪x,unitWord R⟫_ℂ = 0)
    (h : ∀ f, ⟪x,letter B Q hg hs f⟫_ℂ = 0) : x = 0 := by
  apply cyclic B Q hg hs x empty
  refine smear_detects _ _ ?_ x h
  let y := vector B Q hg hs
  change (Frequency.joint D).diagonal y (time ⁻¹' Set.Iio 0) = 0
  rw [← Measure.map_apply Energy.time_measurable measurableSet_Iio,
      Frequency.native_marginal B Q hs,spectrumPositive]

structure Probe {H : HilbertSpace} (U : TranslationAction H) where
  vacuum : H.carrier
  single : TestFunction →L[ℂ] H.carrier
  centered : ∀ f, ⟪vacuum,single f⟫_ℂ = 0
  stable : ∀ p, U.operator p vacuum = vacuum
  shift : ∀ f p, single (testMove (slide p) f) = U.operator p (single f)
  total : ∀ x, ⟪x,vacuum⟫_ℂ = 0 → (∀ f, ⟪x,single f⟫_ℂ = 0) → x = 0

def probeData : Probe D where
  vacuum := unitWord R
  single := letter B Q hg hs
  centered := centered B Q hg hs
  stable := Connected.invariant R
  shift := smear_shift D _
  total := total B Q hg hs

theorem Probe.word_density {H : HilbertSpace} {U : TranslationAction H} (P : Probe U)
    {L : FieldLabels} (v : Words.Word L → H.carrier)
    (vac : v [] = P.vacuum) (trace : L.carrier)
    (one : ∀ f, v [(trace,f)] = P.single f) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  apply dense_of_total (H := H)
  intro x h
  exact P.total x (vac ▸ h []) (fun f => by rw [← one];exact h _)

#print axioms Probe.word_density
#print axioms probeData
#print axioms smear_pair

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Source
