import research.PortTransportInterface
import Foundations.Substitutions.YangMills.WaitingTransport

/-! One port algebra over the full receiver interval. Both orientations
are tested against the entire path. No instantaneous insertion is a label. -/
namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4) (D : Finset (Addr 4))
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
    (onto : Function.Surjective J.embed)
local notation "Inputs" => Gate seq base D F.ell
local notation "Test" => YangMills.TestFunction
local notation "Ω" => vacuum C hp

def intervalTest (a : Inputs) (b : Bool) : OperatorTest C where
  toFun f := (a.waiting J axis i k M onto b f).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top)
  map_add' f g := LinearMap.ext fun v => Subtype.ext (a.waiting_add J axis i k M onto b f g v.val)
  map_smul' c f := LinearMap.ext fun v => Subtype.ext (a.waiting_scale J axis i k M onto b c f v.val)

def intervalGenerators : Set (OperatorTest C) :=
  range fun q : Inputs × Bool => intervalTest J seq axis base D i k M onto q.1 q.2

local notation "S" => intervalGenerators J seq axis base D i k M onto

theorem interval_adjoints : HasAdjoints S := by
  rintro _ ⟨⟨a,b⟩,rfl⟩
  refine ⟨_,Set.mem_range_self (a,!b),?_⟩
  intro f x y
  exact a.waiting_adjoint J axis i k M onto b f (YangMills.conjugateTest f)
    (fun _ => rfl) x.val y.val

theorem interval_apply (a : Inputs) (b : Bool) (f : Test) (v : Full C) :
    (intervalTest J seq axis base D i k M onto a b f v).val =
      a.waiting J axis i k M onto b f v.val := rfl

set_option maxRecDepth 4096 in
theorem interval_local (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M) :
    (fieldSystem hp S).LocalCommutativity := by
  apply locality
  rintro _ ⟨⟨a,d⟩,rfl⟩ _ ⟨⟨b,e⟩,rfl⟩ f g sep
  show _ * _ = _ * _
  apply LinearMap.ext
  intro v
  have other : ∀ x ∈ tsupport g, ∀ y ∈ tsupport f, square (x-y) < 0 := by
    intro x hx y hy
    change minkowskiSquare (d := 3) (x-y) < 0
    rw [← neg_sub,minkowskiSquare_neg]
    exact sep y hy x hx
  apply Subtype.ext
  simp only [Module.End.mul_apply,interval_apply]
  have sep1 : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, square (x-y) < 0 := fun x hx y hy => sep x hx y hy
  have left := Gate.waiting_spacelike J axis i k M onto cut tm causal a b d e f g sep1 v.val
  have right := Gate.waiting_spacelike J axis i k M onto cut tm causal b a e d g f other v.val
  exact left.trans right.symm

def intervalTheory (rep : Motion → (testLabels S).carrier ≃ₗ[ℂ] (testLabels S).carrier) :=
  withFields C hp (wordFields hp S)
    (adjointLabels (interval_adjoints J seq axis base D i k M onto)) rep

theorem interval_w3 (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M)
    (rep : Motion → (testLabels S).carrier ≃ₗ[ℂ] (testLabels S).carrier) :
    (intervalTheory J seq axis base D i k M onto rep).W3 :=
  ⟨word_local hp S (interval_local J seq axis base D i k M onto cut tm causal)⟩

/-- The positive-duration insertion is detected by a test supported
inside any prescribed open neighborhood of its terminal event. -/
theorem interval_live (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (live : a.actionAt J axis Ω ≠ 0)
    {U : Set Momentum} (op : IsOpen U) (hx : a.track i k M a.consumption.port.atTime ∈ U) :
    ∃ f : Test, tsupport f ⊆ U ∧ a.waiting J axis i k M onto false f Ω ≠ 0 := by
  by_contra none
  have h := a.recover_action J axis i k M onto wait le_rfl op hx false
    (ContinuousLinearMap.id ℂ _) Ω 0 (fun f hf => by
      rw [map_zero,ContinuousLinearMap.id_apply]
      exact Classical.byContradiction fun ne => none ⟨f,hf,ne⟩)
  rw [map_zero,ContinuousLinearMap.id_apply] at h
  apply live
  simpa only [Gate.kernel,Gate.directed,Bool.false_eq_true,if_false,Gate.live_end] using h


local notation "K" => Gate.kernel J axis i k M
local notation "R" => Gate.waiting J axis i k M onto

include onto in
theorem interval_order (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (off : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    ∃ f g : Test,
      (∀ p ∈ tsupport f, ∀ q ∈ tsupport g, energy p < energy q ∧ 0 < square (q-p)) ∧
      R a false f (R a true g Ω) ≠ R a true g (R a false f Ω) := by
  let t := a.consumption.port.atTime
  let A := K a false t
  let B := K a true t
  have eq : A = a.actionAt J axis := by
    simp only [A,t,Gate.kernel,Gate.directed,Bool.false_eq_true,if_false,Gate.live_end]
  have rev : A.adjoint = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact a.kernel_adjoint J axis i k M onto false t u v
  by_contra no
  apply directed_conflict A (by rw [eq]; exact fun v => (a.endpoints J axis off v).2.2)
    (by rw [eq]; exact live)
  rw [rev]
  have closed : IsClosed {s : ℝ | K a false s (B Ω) = B (K a false s Ω)} :=
    isClosed_eq (a.kernel_cont J axis i k M false (B Ω))
      (B.continuous.comp (a.kernel_cont J axis i k M false Ω))
  apply closed.closure_subset_iff.mpr _ (show t ∈ closure (Ioo a.arrival.port.atTime t) by
    rw [closure_Ioo wait.ne]; exact ⟨wait.le,le_rfl⟩)
  intro s hs
  let x := a.track i k M s
  let y := a.track i k M t
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {z : Momentum × Momentum |
      energy z.1 < energy z.2 ∧ 0 < square (z.2-z.1)} :=
    (isOpen_lt (energy_cont.comp continuous_fst) (energy_cont.comp continuous_snd)).inter
      (isOpen_lt continuous_const (cs.comp (continuous_snd.sub continuous_fst)))
  obtain ⟨U,V',ou,xu,ov,yv,pair⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show (x,y) ∈ _ from a.track_order i k M hs.2))
  change K a false s (B Ω) = B (K a false s Ω)
  symm
  apply a.recover_action J axis i k M onto hs.1 hs.2.le ou xu false B Ω (B Ω)
  intro f hf
  symm
  apply a.recover_action J axis i k M onto wait le_rfl ov yv true (R a false f) Ω
  intro g hg
  exact Classical.byContradiction fun ne => no ⟨f,g,fun p hp q hq =>
    pair (show (p,q) ∈ U ×ˢ V' from ⟨hf hp,hg hq⟩),ne⟩

local notation "U" => translation (law C)

theorem interval_translation (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (off : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (incl : ∀ d : Bool, ∃ l, ∀ f v, (fields.field l f v).val = R a d f v.val)
    (cov : (withFields C hp fields adj rep).W2) (loc : fields.LocalCommutativity) : False := by
  let endTime := a.consumption.port.atTime
  let p := a.track i k M endTime
  let A := K a false endTime
  let B := K a true endTime
  have eq : A = a.actionAt J axis := by
    simp only [A,endTime,Gate.kernel,Gate.directed,Bool.false_eq_true,if_false,Gate.live_end]
  have rev : A.adjoint = B := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact a.kernel_adjoint J axis i k M onto false endTime u v
  apply directed_conflict A (by rw [eq]; exact fun v => (a.endpoints J axis off v).2.2)
    (by rw [eq]; exact live)
  rw [rev]
  have closed : IsClosed {t | displaced B t (A Ω) = A (displaced B t Ω)} :=
    isClosed_eq (displaced_cont B (A Ω)) (A.continuous.comp (displaced_cont B Ω))
  suffices h : displaced B 0 (A Ω) = A (displaced B 0 Ω) by
    simpa only [displaced,ContinuousLinearMap.comp_apply,neg_zero,translation_zero,
      ContinuousLinearMap.id_apply] using h.symm
  apply closed.closure_subset_iff.mpr _ close_spacelike
  intro t ht
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {z : Momentum × Momentum | square (z.1-z.2) < 0} :=
    isOpen_lt (cs.comp (continuous_fst.sub continuous_snd)) continuous_const
  have good : square (p+t-p) < 0 := by rw [add_sub_cancel_left]; exact ht
  obtain ⟨X,Y,ox,hx,oy,hy,pair⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show (p+t,p) ∈ _ from good))
  have sep : ∀ x ∈ X, ∀ y ∈ Y, square (x-y) < 0 :=
    fun x a y b => pair (show (x,y) ∈ X ×ˢ Y from ⟨a,b⟩)
  apply a.recover_action J axis i k M onto wait le_rfl oy hy false (displaced B t) Ω
  intro f hf
  let T := R a false f
  let Z := displaced T (-t)
  have comm : Z (B Ω) = B (Z Ω) := by
    have pre : IsOpen ((fun x => x+t) ⁻¹' X) := ox.preimage (continuous_id.add_const t)
    apply a.recover_action J axis i k M onto wait le_rfl pre hx true Z Ω
    intro g hg
    obtain ⟨l,hl⟩ := incl false
    obtain ⟨m,hm⟩ := incl true
    let N := fields.field (rep (slide (-t)) l) (testMove (slide (-t)) f)
    let act (r : Momentum) (x : fields.domain) : fields.domain :=
      ⟨action C hp (slide r) x.val,cov.domainInvariant (slide r) x.property⟩
    have act_eq (r : Momentum) (x : fields.domain) :
        (act r x).val = U r x.val := by
      change action C hp (slide r) _ = _
      rw [slide_action]
    have back (v : fields.domain) : act (-t) (act t v) = v := by
      apply Subtype.ext
      rw [act_eq,act_eq,← ContinuousLinearMap.comp_apply,translation_add,neg_add_cancel,translation_zero]
      rfl
    have image (v : fields.domain) : (N v).val = Z v.val := by
      have e : act (-t) (fields.field l f (act t v)) = N (act (-t) (act t v)) :=
        Subtype.ext (cov.fieldCovariance (slide (-t)) l f (act t v))
      rw [back] at e
      rw [← e,act_eq,hl,act_eq]
      simp only [Z,T,displaced,ContinuousLinearMap.comp_apply,neg_neg]
    have e := congrArg (fun v : fields.domain => v.val)
      (loc m (rep (slide (-t)) l) g (testMove (slide (-t)) f)
        (shifted_separation sep hf t hg) fields.vacuum)
    change (fields.field m g (N fields.vacuum)).val = (N (fields.field m g fields.vacuum)).val at e
    rw [hm,image,image,hm,same] at e
    exact e.symm
  have cancel (v : Physical C) : U t (U (-t) v) = v := by
    rw [← ContinuousLinearMap.comp_apply,translation_add,add_neg_cancel,translation_zero]
    rfl
  have moved := congrArg (U t) comm
  simp only [Z,displaced,ContinuousLinearMap.comp_apply,neg_neg,vacuum_fixed,cancel] at moved
  simpa only [T,displaced,ContinuousLinearMap.comp_apply,vacuum_fixed] using moved.symm

theorem interval_hierarchy (a : Inputs)
    (wait : a.arrival.port.atTime < a.consumption.port.atTime)
    (off : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (incl : ∀ d : Bool, ∃ l, ∀ f v, (fields.field l f v).val = R a d f v.val)
    {g : YangMills.GaugeGroup} {W : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy W) (idH : H.H = hilbert C) (idL : H.labels = labels)
    (idT : HEq H.theory (withFields C hp fields adj rep)) (order : ℕ → ℕ) :
    ¬ H.Properties order := by
  intro h
  have transfer : ∀ (space : YangMills.HilbertSpace) (ls : YangMills.FieldLabels)
      (theory : YangMills.WightmanTheory space ls), space = hilbert C → ls = labels →
      HEq theory (withFields C hp fields adj rep) → theory.Axioms →
        (withFields C hp fields adj rep).Axioms := by
    intro space ls theory e q
    subst space
    subst ls
    intro sameT axioms
    exact eq_of_heq sameT ▸ axioms
  have ax := transfer _ _ H.theory idH idL idT h.reconstruction.axioms
  exact interval_translation J seq axis base D i k M onto a wait off live fields adj rep same
    incl ax.w2 ax.w3.locality

theorem interval_laws (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M)
    (a : Inputs) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    ∀ rep, let T := intervalTheory J seq axis base D i k M onto rep
           T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.fields.AdjointAxiom T.adjointLabel ∧ T.W3 ∧ ¬ T.W2 := by
  intro rep T
  have ad := interval_adjoints J seq axis base D i k M onto
  have loc := interval_w3 J seq axis base D i k M onto cut tm causal rep
  refine ⟨rfl,w0 C hp (wordFields hp S) (adjointLabels ad) rep rfl,word_adjoint hp ad,loc,?_⟩
  intro cov
  apply interval_translation J seq axis base D i k M onto a w d live
    (wordFields hp S) (adjointLabels ad) rep rfl _ cov loc.locality
  intro b
  exact ⟨⟨_,Submodule.subset_span (show intervalTest J seq axis base D i k M onto a b ∈ S
    from ⟨(a,b),rfl⟩)⟩,fun _ _ => rfl⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.interval_order
#print axioms NativePisotInterface.interval_hierarchy
#print axioms NativePisotInterface.interval_laws

namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section

theorem waiting_packet {τ : Subst 4} (hτ : τ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin 4 → ℝ) (hb : 1 ≤ β)
      (finite : {o : Overlap 4 | τ.RealOverlap β ℓ o}.Finite)
      (len : τ.LengthVec β ℓ) (p : IsPisotPoly τ.mat.charpoly β),
      letI := nodeFintype finite
      letI := Classical.decEq (Node τ β ℓ)
      let B := packet hb finite len
      let family := stationary hτ p len
      let ctx := canonicalCtx family
      ∃ (_ : Nonempty B.NC) (pos : 0 < massGap B)
        (K : JointVacuum B pos ctx.haar) (onto : Function.Surjective K.embed),
        (τ.mat.det.natAbs = 1 → ∀ x : Ambient τ.mat, ctx.project x = ctx.project (x.1,0)) ∧
        (∀ r : ℝ, 0 ≤ r → ((momentumMeasure B).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        ∀ (seq : ℕ → family.ι) (axis : Fin 4) (base : Addr 4) (i : family.ι),
        ∃ (D : Finset (Addr 4)) (a : Gate seq base D family.ell)
          (_w : a.arrival.port.atTime < a.consumption.port.atTime)
          (_d : Disjoint a.left a.right),
          ConvexCut D ∧ a.port.prev = base ∧ Edge base a.port.site ∧
          ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3, Function.Injective M ∧
          (∀ v, time (M v) = family.ell ⬝ᵥ v) ∧
          ∀ᶠ k in atTop,
            (∃ j : Fin 4, a.port.site = base + Pi.single j 1 ∧
              let flight := family.beta^k * family.ell j
              let hold := family.beta^k * (a.consumption.port.atTime - a.arrival.port.atTime)
              let dt := family.beta^k * (a.consumption.port.atTime - date D family.ell base)
              let dx := ‖spatial (M (real (CausalSectors.jump (family.subst i) k j)))‖
              dx < flight ∧ flight + hold = dt ∧ flight / dt + hold / dt = 1 ∧
              dx / dt = dx / flight * (1 - hold / dt)) ∧
            (∃ f g : YangMills.TestFunction,
              (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, energy x < energy y ∧ 0 < square (y-x)) ∧
              a.waiting K axis i k M onto false f (a.waiting K axis i k M onto true g (vacuum B pos)) ≠
              a.waiting K axis i k M onto true g (a.waiting K axis i k M onto false f (vacuum B pos))) ∧
            (∀ rep, let T := intervalTheory K seq axis base D i k M onto rep
                    T.fields.vacuum.val = vacuum B pos ∧ T.W0 ∧
                    T.fields.AdjointAxiom T.adjointLabel ∧ T.W3 ∧ ¬ T.W2) := by
  obtain ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,_⟩ := two_clock_packet hτ
  let := nodeFintype fin
  let := Classical.decEq (Node τ β ℓ)
  refine ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,?_⟩
  intro seq axis base i
  obtain ⟨D,a,cut,prev,edge,w,d,live⟩ := Gate.delayed_transition K axis seq base
  obtain ⟨M,inj,tm,_,ev⟩ := strict_chart (stationary hτ p len) i
  refine ⟨D,a,w,d,cut,prev,edge,M,inj,tm,ev.mono ?_⟩
  intro k hk
  refine ⟨?_,interval_order K seq axis base D i k M onto a w d live,
    interval_laws K seq axis base D i k M onto cut tm hk.1 a w d live⟩
  obtain ⟨j,hj⟩ := edge
  have law := a.interaction_budget i k j (by rw [prev]; exact hj)
  rw [prev] at law
  exact ⟨j,hj,hk.2 j,law.2.2.1,law.2.2.2.1,law.2.2.2.2 _⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.waiting_packet
#print axioms Foundations.Substitutions.YangMills.Spectral.Gate.interaction_budget
