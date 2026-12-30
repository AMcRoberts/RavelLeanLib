import research.WilsonOperatorSupport
import research.CausalCylinderPhysicalTube
import research.WilsonMeshSpectrum
import research.CausalCylinderSeparatedRows
import research.CausalCylinderMomentumTransport
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Mixed readings on a single surviving Wilson history determine a joint
four-momentum measure. The two time indices are allowed to vary independently. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime LocalHull
open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical InnerProductSpace ENNReal
noncomputable section

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < s)

def mixedOn (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ)
    (u : Moves) (i j : ℕ) (z : ℕ × ℕ) :=
  Fine.reflected g s b (scheduled ((grid g s).frame 0) i)
    (scheduled ((grid g s).frame u) j) (m z.2) (o z.1)

def MomentumRead (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ) (ρ : Measure ℝ)
    (μ : Measure Spacetime) : Prop :=
  IsFiniteMeasure μ ∧ ρ (Set.Iio 0) = 0 ∧
  ∃ cut : HasEnergyCutoffs ρ, ∃ live : Integrable UV.inverseMass ρ,
    ∀ u : Moves, Tangent.Apart 0 u →
    ∃ T : TraceSpace ρ →L[ℂ] TraceSpace ρ,
      (∀ i j, Tendsto (mixedOn b m o u i j) CloverSplit.nested
        (𝓝 ⟪states cut i,T (states cut j)⟫_ℂ)) ∧
      ∀ t, charFun μ (event u t) =
        ⟪UV.source live,T (RealTime.act t (UV.source live))⟫_ℂ

private theorem dense_apart :
    DenseRange (fun p : {a : Moves // Tangent.Apart 0 a} × ℝ => event p.1.val p.2) := by
  let f := fun p : {a : Moves // Tangent.Apart 0 a} × ℝ => event p.1.val p.2
  intro p
  refine event_dense.induction_on (p := fun x => x ∈ closure (Set.range f))
    p isClosed_closure ?_
  rintro ⟨a,t⟩
  have hit : ∀ᶠ n in atTop, Tangent.Apart 0 (a+approach n) := by
    unfold Tangent.Apart
    apply eventually_all.mpr
    intro i
    simp only [map_zero,map_add,approach_at]
    by_cases eq : displacement i a = 0
    · exact Eventually.of_forall fun n => by rw [eq,zero_add]; exact (positive n).ne
    have h : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have q := h.const_add (displacement i a)
    rw [add_zero] at q
    exact (q.eventually_ne eq).mono fun n hn => Ne.symm hn
  have lim := approach_zero.const_add (event a t)
  rw [add_zero] at lim
  refine mem_closure_of_tendsto lim (hit.mono fun n hn => ?_)
  exact ⟨(⟨a+approach n,hn⟩,t),by unfold f; rw [← event_add,add_zero]⟩

private theorem matrix_unique {ρ : Measure ℝ} (cut : HasEnergyCutoffs ρ)
    (hn : ρ (Set.Iio 0) = 0) {J T : TraceSpace ρ →L[ℂ] TraceSpace ρ}
    (same : ∀ i j, ⟪states cut i,J (states cut j)⟫_ℂ =
      ⟪states cut i,T (states cut j)⟫_ℂ) : J = T := by
  have dense : DenseRange (Finsupp.linearCombination ℂ (states cut)) := state_span hn cut
  apply ContinuousLinearMap.ext
  intro y
  refine dense.induction_on (p := fun w => J w = T w) y
    (isClosed_eq J.continuous T.continuous) ?_
  intro f
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul]
  apply congrArg (f j • ·)
  apply ext_inner_left ℂ
  intro x
  refine dense.induction_on (p := fun z =>
    ⟪z,J (states cut j)⟫_ℂ = ⟪z,T (states cut j)⟫_ℂ) x
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
  intro a
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_smul_left,same]

theorem momentum_unique {b : Thread (Fine.forgetGrid g s)} {ρ : Measure ℝ}
    {μ ν : Measure Spacetime} (l : MomentumRead b m o ρ μ)
    (r : MomentumRead b m o ρ ν) : μ = ν := by
  obtain ⟨fm,hn,cut,live,left⟩ := l
  obtain ⟨fn,_,_,_,right⟩ := r
  apply Measure.ext_of_charFun
  funext p
  refine dense_apart.induction_on (p := fun x => charFun μ x = charFun ν x) p
    (isClosed_eq continuous_charFun continuous_charFun) ?_
  rintro ⟨⟨u,hu⟩,t⟩
  obtain ⟨J,mj,cj⟩ := left u hu
  obtain ⟨T,mt,ct⟩ := right u hu
  have eq := matrix_unique cut hn (J := J) (T := T)
    (fun i j => tendsto_nhds_unique (mj i j) (mt i j))
  exact (cj t).trans (eq ▸ (ct t).symm)

local notation "G" => native B Q
local notation "R" => SpaceTime.translations G

def projectedLaw :=
  Frequency.law R (Source.continuousPart G (Source.origin B hg hs))

theorem momentum_read (b : Thread (Fine.forgetGrid g s)) :
    MomentumRead b m o S.spectrum (projectedLaw B Q hg hs) := by
  let x := Source.seed (S := S) hg hs
  let L := includeAt B 0
  refine ⟨Frequency.finite_law _ _,B.E.hn,B.E.cut,
    UV.critical_energy hg hs S.pair.axial S.pair.spectral,fun u sep => ?_⟩
  let T := L.toContinuousLinearMap.adjoint.comp (includeAt B u).toContinuousLinearMap
  have cross (y z : TraceSpace S.spectrum) :
      ⟪y,T z⟫_ℂ = ⟪includeAt B 0 y,includeAt B u z⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap y _
  refine ⟨T,fun i j => ?_,fun t => ?_⟩
  · rw [cross]
    refine (scheduled_limit hs B 0 u i j).congr fun z => ?_
    exact (Fine.reflected_exact g s hs b _ _ _ _).symm
  · rw [projectedLaw,Frequency.representation,cross,Tangent.separated_inner B Q hs sep]
    have shifted : (R).operator (event u t) (Tangent.kept B Q 0 x) =
        Tangent.kept B Q u (RealTime.act t x) := by
      apply ext_inner_left ℂ
      intro y
      refine (Source.restricted_pair G y (L x) u t).trans ?_
      change ⟪y.val,Q.op u t (includeAt B 0 x)⟫_ℂ = _
      rw [Q.placed,zero_add]
      have normal := Source.orth G (includeAt B u (RealTime.act t x)) y
      rw [Source.remainder,inner_sub_right] at normal
      exact sub_eq_zero.mp normal
    exact congrArg (fun z => ⟪Tangent.kept B Q 0 x,z⟫_ℂ) shifted


/-- Remove precisely the invariant vector's momentum atom. -/
private theorem constant_atom {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier) :
    Frequency.law T (constantPart T x) =
      ENNReal.ofReal (‖constantPart T x‖^2) • Measure.dirac (0 : Spacetime) := by
  let : IsFiniteMeasure (ENNReal.ofReal (‖constantPart T x‖^2) • Measure.dirac (0:Spacetime)) := by
    constructor
    rw [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _),smul_eq_mul,Pi.one_apply,mul_one]
    exact ENNReal.ofReal_lt_top
  apply Measure.ext_of_charFun
  funext p
  rw [Frequency.representation,part_fixed,inner_self_eq_norm_sq_to_K,
    charFun_apply,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sq_nonneg _)]
  simp [Complex.real_smul]

def offOrigin (μ : Measure Spacetime) := μ.restrict ({0}ᶜ : Set Spacetime)

theorem connected_law :
    offOrigin (projectedLaw B Q hg hs) =
      Frequency.law (Connected.dynamics R) (Source.vector B Q hg hs) := by
  let μ := Frequency.law (Connected.dynamics R) (Source.vector B Q hg hs)
  have off : μ.restrict {0}ᶜ = μ := by
    have e := Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton 0)
    rw [Measure.restrict_eq_zero.mpr (show μ {0} = 0 from source_origin_null B Q hg hs),
      zero_add] at e
    exact e
  have z : (Measure.dirac (0:Spacetime)).restrict {0}ᶜ = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl,Set.indicator_of_notMem]
    exact fun h => h rfl
  unfold offOrigin projectedLaw
  rw [← Source.law_split,constant_atom,Measure.restrict_add,Measure.restrict_smul,z,
    smul_zero,add_zero]
  exact off

/-- A single joint read of the two energy components and the full
four-momentum law. Its definition does not mention the chosen realization. -/
def JointRead (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ)
    (data : (Measure ℝ × Measure ℝ) × Measure Spacetime) :=
  Samples b m o data.1.1 data.1.2 ∧ MomentumRead b m o (data.1.1 + data.1.2) data.2

theorem joint_unique {b : Thread (Fine.forgetGrid g s)} {x y}
    (h : JointRead b m o x) (k : JointRead b m o y) : x = y := by
  have eq : x.1 = y.1 := samples_unique h.1 k.1
  have e := h.2
  rw [eq] at e
  exact Prod.ext eq (momentum_unique e k.2)

local notation "DYN" => Connected.dynamics R
local notation "PV" => Frequency.joint DYN

/-- The mixed Wilson readings determine the physical two-point kernel
and every null spectral projection on the translated Hilbert space. -/
def MotionRead (b : Thread (Fine.forgetGrid g s)) : Prop :=
  (∃! x, JointRead b m o x) ∧
  ∀ x, JointRead b m o x →
    x.1.1 + x.1.2 = S.spectrum ∧
    Source.PhysicalTube.restoreJoint (offOrigin x.2) = Source.PhysicalTube.momentum B Q hg hs ∧
    (∀ f k : TestFunction, ⟪Source.letter B Q hg hs f,Source.letter B Q hg hs k⟫_ℂ =
      ∫ p, ⟪Source.weight p * Source.transform f p,Source.weight p * Source.transform k p⟫_ℂ
        ∂offOrigin x.2) ∧
    (∀ u : Set Spacetime, MeasurableSet u →
      ((PV).projection u = 0 ↔ 0 ∉ u ∧ offOrigin x.2 u = 0)) ∧
    ∀ u : Set ℝ, MeasurableSet u →
      ((PV).projection (time ⁻¹' u) = 0 ↔ 0 ∉ u ∧ x.1.1 u = 0)

set_option maxHeartbeats 800000 in
theorem motion_read (b : Thread (Fine.forgetGrid g s)) :
    MotionRead B Q hg hs b := by
  let y := ((Tangent.visible B Q hg hs + Tangent.fixed B Q hg hs,Tangent.hidden B Q hg hs),
    projectedLaw B Q hg hs)
  have ok : JointRead b m o y := by
    refine ⟨native_samples B Q hg hs b,?_⟩
    dsimp only [y]
    rw [Tangent.partition B Q hg hs]
    exact momentum_read B Q hg hs b
  refine ⟨⟨y,ok,fun x h => joint_unique h ok⟩,fun x h => ?_⟩
  have eq := joint_unique h ok
  subst x
  dsimp only [y]
  rw [connected_law]
  exact ⟨Tangent.partition B Q hg hs,rfl,Source.smear_pair DYN (Source.vector B Q hg hs),
    fun _ hu => momentum_support B Q hg hs hu,fun _ hu => sampled_bands B Q hg hs ok.1 hu⟩


/-- Pull both orders through a further refinement. All mixed entries
are pulled at the same indices. -/
private theorem refine_order {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hr : Tendsto r atTop atTop) :
    Tendsto (fun z : ℕ × ℕ => (r z.1,l z.2)) CloverSplit.nested CloverSplit.nested :=
  fun _ h => eventually_curry_iff.mpr (hr.eventually
    ((eventually_curry_iff.mp h).mono fun _ h' => hl.eventually h'))

set_option maxHeartbeats 700000 in
theorem refine_read {b : Thread (Fine.forgetGrid g s)} {x} (data : JointRead b m o x)
    {l r : ℕ → ℕ} (hl : Tendsto l atTop atTop) (hr : Tendsto r atTop atTop) :
    JointRead b (m ∘ l) (o ∘ r) x := by
  have sub := refine_order hl hr
  obtain ⟨⟨pc,qc,seq⟩,fin,hn,cut,live,values⟩ := data
  refine ⟨⟨pc,qc,fun i => ?_⟩,fin,hn,cut,live,fun u sep => ?_⟩
  · obtain ⟨d,e,atGrid,ld,le⟩ := seq i
    refine ⟨d,e,fun n => ?_,ld,le⟩
    have same (u : Moves) : pairOn b (m ∘ l) (o ∘ r) i u =
        pairOn b m o i u ∘ (fun z : ℕ × ℕ => (r z.1,l z.2)) := rfl
    rw [same,same]
    refine ⟨(atGrid n).1.comp sub,?_⟩
    exact ((atGrid n).2.comp sub).congr fun _ => rfl
  · obtain ⟨T,lim,val⟩ := values u sep
    refine ⟨T,fun i j => ?_,val⟩
    have same : mixedOn b (m ∘ l) (o ∘ r) u i j =
        mixedOn b m o u i j ∘ (fun z : ℕ × ℕ => (r z.1,l z.2)) := rfl
    rw [same]
    exact (lim i j).comp sub

/-- Every cofinal schedule after selection has exactly the same three
measures and the same set of possible normalizations. -/
def RefinementRead (b : Thread (Fine.forgetGrid g s)) (m o : ℕ → ℕ) :=
  ∃ x, JointRead b m o x ∧ ∀ l r : ℕ → ℕ, Tendsto l atTop atTop → Tendsto r atTop atTop →
    (∀ y, JointRead b (m ∘ l) (o ∘ r) y ↔ y = x) ∧
    scaleSet b (m ∘ l) (o ∘ r) = scaleSet b m o

include B Q hg hs in
theorem refinement_read (b : Thread (Fine.forgetGrid g s)) :
    RefinementRead b m o := by
  obtain ⟨⟨x,data,_⟩,_⟩ := motion_read B Q hg hs b
  refine ⟨x,data,fun l r hl hr => ?_⟩
  have next := refine_read data hl hr
  refine ⟨fun y => ⟨fun h => joint_unique h next,fun eq => eq.symm ▸ next⟩,?_⟩
  ext c
  constructor
  · rintro ⟨pos,μ,ν,spec,cal⟩
    have eq := samples_unique spec next.1
    exact ⟨pos,x.1.1,x.1.2,data.1,by rw [← (Prod.mk.inj eq).1,← (Prod.mk.inj eq).2]; exact cal⟩
  · rintro ⟨pos,μ,ν,spec,cal⟩
    have eq := samples_unique spec data.1
    exact ⟨pos,x.1.1,x.1.2,next.1,by rw [← (Prod.mk.inj eq).1,← (Prod.mk.inj eq).2]; exact cal⟩

end
end Foundations.Logic.Survival.ExactWilson.Modular
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.momentum_unique
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.momentum_read
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.connected_law
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.motion_read
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.refinement_read
