import research.AdelicTransportInterface
import Foundations.Substitutions.YangMills.PortTransport

/-! A shared refinement frame with the local receiver clock. An active
port is selected by the decoded prefix and the incoming interval. -/
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4) (D : Finset (Addr 4))
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)

local notation "Gates" => Gate seq base D F.ell
local notation "point" => position (F.subst i) F.beta k M

def portTest (a : Gates) : OperatorTest C where
  toFun f := f (point a.port) • ((a.actionAt J axis).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top))
  map_add' f g := by rw [add_apply,add_smul]
  map_smul' c f := by rw [smul_apply,smul_assoc]; rfl

def portGenerators := range (portTest J seq axis base D i k M)

local notation "S" => portGenerators J seq axis base D i k M
local notation "fields" => wordFields hp S

theorem port_adjoints (onto : Function.Surjective J.embed) : HasAdjoints S := by
  rintro _ ⟨a,rfl⟩
  refine ⟨_,Set.mem_range_self a.reverse,?_⟩
  intro f x y
  change ⟪f (point a.port) • a.actionAt J axis x.val,y.val⟫_ℂ =
    ⟪x.val,starRingEnd ℂ (f (point a.port)) • a.reverse.actionAt J axis y.val⟫_ℂ
  rw [inner_smul_left,inner_smul_right,a.reverse_inner J axis onto]

theorem port_domain (onto : Function.Surjective J.embed) (mem : base ∈ D) :
    (fields).DomainAxioms where
  normalizedVacuum := vacuum_unit C hp
  denseDomain := by
    apply J.dense_windows seq (by decide) axis onto
    · exact Submodule.subset_span ⟨[],rfl⟩
    let H := wordDomain hp S
    let stable := fun (A : Physical C →L[ℂ] Physical C) => ∀ v ∈ H, A v ∈ H
    have all : ∀ X : Set (ShiftSpace F seq), IsClopen X →
        stable (J.event (decoded seq (by decide) axis X)) := by
      apply Gate.generated J seq axis F.ell onto mem
      · intro A h v hv
        exact H.sub_mem hv (h v hv)
      · intro A B h g v hv
        exact h _ (g _ hv)
      intro a _ v hv
      obtain ⟨f,hf,_⟩ := bump (point a.port) univ Filter.univ_mem
      let l : (testLabels S).carrier := ⟨_,Submodule.subset_span (Set.mem_range_self a)⟩
      have e := word_invariant hp S l f v hv
      change f (point a.port) • a.actionAt J axis v ∈ H at e
      rwa [hf,one_smul] at e
    exact fun X hx => H.le_topologicalClosure
      (all X hx _ (Submodule.subset_span ⟨[],rfl⟩))
  cyclicVacuum := word_cyclic hp _
  tempered A v := by
    let x := ambient hp S v
    change Continuous (fun f => (A.val f x).val)
    have h := A.property
    generalize A.val = B at *
    induction h using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨a,rfl⟩ := hb
      have e : Continuous (fun b : BoundedContinuousFunction Momentum ℂ => b (point a.port)) :=
        continuous_eval_const _
      have ev : Continuous (fun f : YangMills.TestFunction => f (point a.port)) :=
        e.comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Momentum ℂ).continuous
      exact ev.smul (continuous_const (y := a.actionAt J axis x.val))
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

theorem port_pair (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M) :
    ∀ A ∈ S, ∀ B ∈ S, ∀ f g, YangMills.FieldSystem.SpacelikeSeparated f g →
      Commute (A f) (B g) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ f g sep
  by_cases hf : f (point a.port) = 0
  · have z : portTest J seq axis base D i k M a f = 0 := by
      simp only [portTest, LinearMap.coe_mk, AddHom.coe_mk, hf, zero_smul]
    rw [z]
    exact Commute.zero_left _
  by_cases hg : g (point b.port) = 0
  · have z : portTest J seq axis base D i k M b g = 0 := by
      simp only [portTest, LinearMap.coe_mk, AddHom.coe_mk, hg, zero_smul]
    rw [z]
    exact Commute.zero_right _
  have sp := sep _ (subset_tsupport _ hf) _ (subset_tsupport _ hg)
  have det : (F.subst i).mat.det ≠ 0 := by rw [F.same_mat]; exact F.nonsingular
  apply Commute.smul_left
  apply Commute.smul_right
  show _ * _ = _ * _
  apply LinearMap.ext
  intro v
  exact Subtype.ext (Gate.spacelike J axis cut det (zero_lt_one.trans F.pisot.2.1)
    (F.lengths i) tm causal a b sp v.val)

theorem port_local (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M) :
    (fields).LocalCommutativity := by
  exact word_local hp _ (locality hp _ (port_pair J seq axis base D i k M cut tm causal))

def portLabel (a : Gates) : (testLabels S).carrier :=
  ⟨portTest J seq axis base D i k M a,Submodule.subset_span (Set.mem_range_self a)⟩

theorem port_eval (a : Gates) (f : YangMills.TestFunction) (v : (fields).domain) :
    ((fields).field (portLabel J seq axis base D i k M a) f v).val =
      f (point a.port) • a.actionAt J axis v.val := rfl

theorem port_response (cut : ConvexCut D) (mem : base ∈ D)
    (fan : ∀ j : Fin 4, base + Pi.single j 1 ∈ D)
    (strict : ∀ j, ‖spatial (M (real (CausalSectors.jump (F.subst i) k j)))‖ < F.beta^k * F.ell j) :
    ∃ (a b : Gates) (f g : YangMills.TestFunction), 0 < square (point b.port - point a.port) ∧
      f (point a.port) = 1 ∧ g (point b.port) = 1 ∧
      let A := portLabel J seq axis base D i k M a
      let B := portLabel J seq axis base D i k M b
      (fields).field A f ((fields).field B g (fields).vacuum) ≠
        (fields).field B g ((fields).field A f (fields).vacuum) := by
  obtain ⟨a,b,ha,⟨j,hb⟩,_,ne⟩ := first_response seq axis F.ell J cut mem fan
  obtain ⟨f,hf,_⟩ := bump (point a.port) univ Filter.univ_mem
  obtain ⟨g,hg,_⟩ := bump (point b.port) univ Filter.univ_mem
  refine ⟨a,b,f,g,?_,hf,hg,?_⟩
  · rw [ha,hb]
    exact first_timelike base F.ell cut mem j (fan j) (F.subst i) (zero_lt_one.trans F.pisot.2.1)
      k M (strict j)
  intro A B eq
  have e := congrArg (fun v : (fields).domain => v.val) eq
  have ea (v : (fields).domain) :
      ((fields).field A f v).val = a.actionAt J axis v.val :=
    (port_eval J seq axis base D i k M a f v).trans (by rw [hf,one_smul])
  have eb (v : (fields).domain) :
      ((fields).field B g v).val = b.actionAt J axis v.val :=
    (port_eval J seq axis base D i k M b g v).trans (by rw [hg,one_smul])
  apply ne
  exact ((ea ((fields).field B g (fields).vacuum)).trans (congrArg (a.actionAt J axis) (eb (fields).vacuum))).symm.trans
    (e.trans ((eb ((fields).field A f (fields).vacuum)).trans (congrArg (b.actionAt J axis) (ea (fields).vacuum))))

end
end NativePisotInterface
#print axioms NativePisotInterface.port_domain
#print axioms NativePisotInterface.port_local
#print axioms NativePisotInterface.port_response

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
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

local notation "Gates" => Gate seq base D F.ell
local notation "point" => position (F.subst i) F.beta k M
local notation "S" => portGenerators J seq axis base D i k M
local notation "Fld" => wordFields hp S

variable (onto : Function.Surjective J.embed)
    (rep : Motion → (testLabels (portGenerators J seq axis base D i k M)).carrier ≃ₗ[ℂ] (testLabels (portGenerators J seq axis base D i k M)).carrier)

def portTheory (sur : Function.Surjective J.embed)
    (R : Motion → (testLabels (portGenerators J seq axis base D i k M)).carrier ≃ₗ[ℂ] (testLabels (portGenerators J seq axis base D i k M)).carrier) :=
  withFields C hp (Fld) (adjointLabels (port_adjoints J seq axis base D i k M sur)) R

local notation "T" => portTheory J seq axis base D i k M onto rep

theorem port_w3 (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M) :
    (T).W3 := ⟨port_local J seq axis base D i k M cut tm causal⟩

theorem port_w1 (mem : base ∈ D) : (T).W1 :=
  ⟨port_domain J seq axis base D i k M onto mem,word_adjoint hp (port_adjoints J seq axis base D i k M onto)⟩

theorem port_off (f : YangMills.TestFunction) (off : ∀ a : Gates, f (point a.port) = 0)
    (l : (testLabels S).carrier) (v : (Fld).domain) :
    ((Fld).field l f v).val = 0 := by
  let x := ambient hp S v
  change (l.val f x).val = 0
  have h := l.property
  generalize l.val = B at *
  induction h using Submodule.span_induction with
  | mem _ hb =>
    obtain ⟨a,rfl⟩ := hb
    change f (point a.port) • a.actionAt J axis x.val = 0
    rw [off,zero_smul]
  | zero => rfl
  | add A B _ _ ha hb =>
    change (A f x).val + (B f x).val = 0
    rw [ha,hb,zero_add]
  | smul c A _ h =>
    change c • (A f x).val = 0
    rw [h,smul_zero]

/-- Arbitrary receiver dates do not fill the spatial complement of a
finite cut. A spatial translation of the root test can miss every port. -/
theorem fixed_cut (mem : base ∈ D) : ¬ (T).W2 := by
  intro cov
  let p := start base F.ell mem
  let h : (Set.univ : Set (ShiftSpace F seq)) ⊆ slice seq base p :=
    (start_all seq base mem).symm.subset
  let a := Gate.indicator p _ isClopen_univ h (available_all seq p.r)
  let l := portLabel J seq axis base D i k M a
  let X := point p
  let loc := fun y : Addr 4 => spatial (M (real (chart (F.subst i) k 0 y)))
  let R := loc '' (D : Set (Addr 4))
  have fin : R.Finite := D.finite_toSet.image loc
  obtain ⟨q,hq⟩ := fin.exists_notMem
  let y : Momentum := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) q.ofLp (energy X))
  have yq : space y = q := by
    ext j
    exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ j
  let t := y-X
  have openSet : IsOpen {u : Momentum | space (u+t) ∉ R} :=
    fin.isClosed.isOpen_compl.preimage (space_cont.comp (continuous_id.add_const t))
  have inside : X ∈ {u : Momentum | space (u+t) ∉ R} := by
    change space (X+(y-X)) ∉ R
    rw [add_sub_cancel,yq]
    exact hq
  obtain ⟨f,hf,miss⟩ := bump X _ (openSet.mem_nhds inside)
  have off (c : Gates) : testMove (slide t) f (point c.port) = 0 := by
    rw [test_formula]
    change f (((1 : Frameˣ)⁻¹).val (point c.port - t)) = 0
    rw [inv_one]
    apply miss
    change ¬ space (point c.port - t + t) ∉ R
    rw [sub_add_cancel]
    exact not_not.mpr ⟨c.port.site,c.port.site_mem,(pos_space c.port).symm⟩
  have eval : ((Fld).field l f (Fld).vacuum).val = vacuum C hp := by
    refine (port_eval J seq axis base D i k M a f (Fld).vacuum).trans ?_
    change f X • (Gate.indicator p _ isClopen_univ h (available_all seq p.r)).actionAt J axis (vacuum C hp) = _
    rw [hf,one_smul,Gate.indicator_apply J axis p _ isClopen_univ h (available_all seq p.r),decoded,preimage_univ,
      ← J.initial,J.apply_event,full]
    rfl
  let v : (Fld).domain := ⟨action C hp (slide t) (Fld).vacuum.val,
    cov.domainInvariant (slide t) (Fld).vacuum.property⟩
  have eq : action C hp (slide t) ((Fld).field l f (Fld).vacuum).val =
      ((Fld).field (rep (slide t) l) (testMove (slide t) f) v).val :=
    cov.fieldCovariance (slide t) l f (Fld).vacuum
  rw [eval,action_vacuum,port_off J seq axis base D i k M _ off] at eq
  exact (norm_ne_zero_iff.mp ((vacuum_unit C hp).trans_ne one_ne_zero)) eq

end
end NativePisotInterface
#print axioms NativePisotInterface.port_w3
#print axioms NativePisotInterface.port_w1
#print axioms NativePisotInterface.fixed_cut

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
    (i : F.ι)

/-- Locality and a strict timelike response for the same labels, at
every sufficiently deep refinement, with no change of the Haar vacuum. -/
def ClockedResponse (onto : Function.Surjective J.embed) : Prop :=
    ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3, Function.Injective M ∧
      (∀ v, time (M v) = F.ell ⬝ᵥ v) ∧
      (∀ x, spatial (M (proj (canonicalCtx F).u F.ell x)) = spatial (M x)) ∧
      ∀ᶠ k in atTop,
        let S := portGenerators J seq axis base D i k M
        let point := position (D := D) (ℓ := F.ell) (F.subst i) F.beta k M
        ∀ rep : Motion → (testLabels S).carrier ≃ₗ[ℂ] (testLabels S).carrier,
          let T := portTheory J seq axis base D i k M onto rep
          T.fields.vacuum.val = vacuum C hp ∧ T.W0 ∧ T.W1 ∧ T.W3 ∧ ¬ T.W2 ∧
          ∃ (a b : Gate seq base D F.ell) (f g : YangMills.TestFunction),
            0 < square (point b.port - point a.port) ∧
            f (point a.port) = 1 ∧ g (point b.port) = 1 ∧
            let H := wordFields hp (portGenerators J seq axis base D i k M)
            let A := portLabel J seq axis base D i k M a
            let B := portLabel J seq axis base D i k M b
            H.field A f (H.field B g H.vacuum) ≠
              H.field B g (H.field A f H.vacuum)

theorem port_packet (onto : Function.Surjective J.embed) (cut : ConvexCut D)
    (mem : base ∈ D) (fan : ∀ j : Fin 4, base + Pi.single j 1 ∈ D) :
    ClockedResponse J seq axis base D i onto := by
  obtain ⟨M,inj,tm,quotient,ev⟩ := strict_chart F i
  refine ⟨M,inj,tm,quotient,ev.mono ?_⟩
  intro k hk S point rep T
  refine ⟨rfl,?_,port_w1 J seq axis base D i k M onto rep mem,
    port_w3 J seq axis base D i k M onto rep cut tm hk.1,
    fixed_cut J seq axis base D i k M onto rep mem,
    ?_⟩
  exact w0 C hp (wordFields hp S) (adjointLabels (port_adjoints J seq axis base D i k M onto)) rep rfl
  dsimp only [point]
  exact port_response J seq axis base D i k M cut mem fan hk.2

end
end NativePisotInterface
#print axioms NativePisotInterface.port_packet

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (axis : Fin 4)

local notation "Ω" => vacuum C hp
local notation "U" => translation (law C)
local notation "W" => ShiftSpace F seq
local notation "P" => fun s : Set W => J.event (decoded seq (by decide) axis s)

/-- Two bounded point responses at the same opening would have to
commute on the vacuum if both W2 and W3 held. Translate the second
response through spacelike displacements and use strong continuity. -/
theorem opening_obstruction (x : Momentum)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = vacuum C hp)
    (A B : Physical C →L[ℂ] Physical C) (a b : labels.carrier)
    (ha : ∀ f v, (fields.field a f v).val = f x • A v.val)
    (hb : ∀ f v, (fields.field b f v).val = f x • B v.val)
    (cov : (withFields C hp fields adj rep).W2) (loc : fields.LocalCommutativity) :
    A (B (vacuum C hp)) = B (A (vacuum C hp)) := by
  have closed : IsClosed {t | A (U t (B Ω)) = displaced B t (A Ω)} :=
    isClosed_eq (A.continuous.comp (strong (law C) (B Ω))) (displaced_cont B (A Ω))
  suffices h : (0 : Momentum) ∈ {t | A (U t (B Ω)) = displaced B t (A Ω)} by
    change A (U 0 (B Ω)) = displaced B 0 (A Ω) at h
    simpa only [displaced,ContinuousLinearMap.comp_apply,neg_zero,translation_zero,
      ContinuousLinearMap.id_apply] using h
  apply closed.closure_subset_iff.mpr _ close_spacelike
  intro t ht
  obtain ⟨f,g,hf,hg,sep⟩ := spaced_tests x t ht
  let X := fields.field a (YangMills.conjugateTest f)
  let Y := fields.field (rep (slide t) b) g
  have hx (v : fields.domain) : (X v).val = A v.val := by
    have e : YangMills.conjugateTest f x = 1 := by
      change star (f x) = 1
      rw [hf,star_one]
    exact (ha _ v).trans (by rw [e,one_smul])
  let act (r : Momentum) (v : fields.domain) : fields.domain :=
    ⟨action C hp (slide r) v.val,cov.domainInvariant (slide r) v.property⟩
  have act_eq (r : Momentum) (v : fields.domain) : (act r v).val = U r v.val := by
    change action C hp (slide r) _ = _
    rw [slide_action]
  have back (v : fields.domain) : act t (act (-t) v) = v := by
    apply Subtype.ext
    rw [act_eq,act_eq,← ContinuousLinearMap.comp_apply,translation_add,add_neg_cancel,translation_zero]
    rfl
  let test := testMove (slide t)⁻¹ g
  have tv : test x = 1 := by
    unfold test
    rw [test_formula]
    change g (((((1 : Frameˣ)⁻¹)⁻¹).val) (x - -(((1 : Frameˣ)⁻¹).val t))) = 1
    rw [inv_one,inv_one,sub_neg_eq_add]
    exact hg
  have hy (v : fields.domain) : (Y v).val = U t (B (U (-t) v.val)) := by
    have e : act t (fields.field b test (act (-t) v)) =
        fields.field (rep (slide t) b) (testMove (slide t) test) (act t (act (-t) v)) :=
      Subtype.ext (cov.fieldCovariance (slide t) b test (act (-t) v))
    have tt : testMove (slide t) test = g := by
      unfold test
      rw [← test_mul,mul_inv_cancel,test_one]
    rw [back,tt] at e
    unfold Y
    rw [← e,act_eq,hb,tv,one_smul,act_eq]
  have comm : A (U t (B Ω)) = U t (B (U (-t) (A Ω))) := by
    have e := congrArg (fun v : fields.domain => v.val)
      (loc a (rep (slide t) b) _ _ sep fields.vacuum)
    change (X (Y fields.vacuum)).val = (Y (X fields.vacuum)).val at e
    rw [hx,hy,hy,hx,same,vacuum_fixed] at e
    exact e
  exact comm

end
end NativePisotInterface
#print axioms NativePisotInterface.opening_obstruction

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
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

local notation "S" => portGenerators J seq axis base D i k M

/-- Transport precisely the same port labels, state vectors and
adjoints through the native Poincaré action. -/
def movingPorts (sur : Function.Surjective J.embed) :=
  withFields C hp (wordFields hp (orbitLabels hp S))
    (adjointLabels (orbit_adjoints hp (port_adjoints J seq axis base D i k M sur)))
    (orbitRep hp S)

local notation "T" => movingPorts J seq axis base D i k M onto

theorem moving_ports (cut : ConvexCut D) (mem : base ∈ D)
    (fan : ∀ j : Fin 4, base + Pi.single j 1 ∈ D) :
    (T).fields.vacuum.val = vacuum C hp ∧ (T).W0 ∧ (T).W1 ∧ (T).W2 ∧ ¬ (T).W3 := by
  have cov := orbit_w2 hp S
    (adjointLabels (orbit_adjoints hp (port_adjoints J seq axis base D i k M onto)))
  refine ⟨rfl,w0 C hp _ _ _ rfl,⟨orbit_domain hp S
    (port_domain J seq axis base D i k M onto mem) ?_,
    word_adjoint hp (orbit_adjoints hp (port_adjoints J seq axis base D i k M onto))⟩,cov,?_⟩
  · rintro _ ⟨a,rfl⟩ v
    let x := position (F.subst i) F.beta k M a.port
    have e : Continuous (fun b : BoundedContinuousFunction Momentum ℂ => b x) :=
      continuous_eval_const _
    have ev : Continuous (fun f : YangMills.TestFunction => f x) :=
      e.comp (SchwartzMap.toBoundedContinuousFunctionCLM ℂ Momentum ℂ).continuous
    exact ev.smul (continuous_const (y := a.actionAt J axis v.val))
  intro loc
  obtain ⟨a,b,_,_,⟨c,hc,e⟩,ne⟩ := first_response seq axis F.ell J cut mem fan
  let label := fun q : Gate seq base D F.ell =>
    (⟨portTest J seq axis base D i k M q,
       Submodule.subset_span (orbit_contains hp S (Set.mem_range_self q))⟩ : Orbit hp S)
  let x := position (F.subst i) F.beta k M a.port
  apply ne
  refine opening_obstruction (hp := hp) x (wordFields hp (orbitLabels hp S)) _
    (orbitRep hp S) rfl _ _ (label a) (label c) (fun _ _ => rfl) ?_ cov loc.locality
  intro f v
  change f (position (F.subst i) F.beta k M c.port) • c.actionAt J axis v.val = _
  rw [hc,e]

theorem port_hierarchy_obstruction (cut : ConvexCut D) (mem : base ∈ D)
    (fan : ∀ j : Fin 4, base + Pi.single j 1 ∈ D)
    {g : YangMills.GaugeGroup} {w : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy w) (ident : HEq H.theory (T)) (sameH : H.H = hilbert C)
    (sameL : H.labels = testLabels (orbitLabels hp S)) (order : ℕ → ℕ) :
    ¬ H.Properties order := by
  intro h
  apply (moving_ports J seq axis base D i k M onto cut mem fan).2.2.2.2
  have transfer : ∀ (space : YangMills.HilbertSpace) (labels : YangMills.FieldLabels)
      (theory : YangMills.WightmanTheory space labels), space = hilbert C →
      labels = testLabels (orbitLabels hp S) →
      HEq theory (T) → theory.W3 → (T).W3 := by
    intro space labels theory e f
    subst space
    subst labels
    intro same w3
    exact eq_of_heq same ▸ w3
  exact transfer _ _ H.theory sameH sameL ident h.reconstruction.axioms.w3

end
end NativePisotInterface
#print axioms NativePisotInterface.moving_ports
#print axioms NativePisotInterface.port_hierarchy_obstruction

namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section

/-- One mass packet and Haar embedding, through every convex observation
cut containing the source and its first four outgoing faces. -/
theorem two_clock_packet {τ : Subst 4} (hτ : τ.InvertiblePisot) :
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
        ∀ (seq : ℕ → family.ι) (axis : Fin 4) (base : Addr 4)
          (D : Finset (Addr 4)) (i : family.ι),
          ConvexCut D → base ∈ D → (∀ j : Fin 4, base + Pi.single j 1 ∈ D) →
          ClockedResponse K seq axis base D i onto ∧
          ∀ (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3),
            let T := movingPorts K seq axis base D i k M onto
            T.fields.vacuum.val = vacuum B pos ∧ T.W0 ∧ T.W1 ∧ T.W2 ∧ ¬ T.W3 := by
  obtain ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,_⟩ := adelic_packet hτ
  let := nodeFintype fin
  let := Classical.decEq (Node τ β ℓ)
  refine ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,?_⟩
  intro seq axis base D i cut mem fan
  exact ⟨port_packet K seq axis base D i onto cut mem fan,
    fun k M => moving_ports K seq axis base D i k M onto cut mem fan⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.two_clock_packet

namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}

/-- The public adjoint axiom on a dense domain determines the location
of an adjoint even if it has a different name in the label space. -/
theorem point_adjoint {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (domain : fields.DomainAxioms) (ha : fields.AdjointAxiom adj)
    (a : labels.carrier) (x : Momentum) (A : Physical C →L[ℂ] Physical C)
    (point : ∀ f v, (fields.field a f v).val = f x • A v.val)
    (f : YangMills.TestFunction) (v : fields.domain) :
    (fields.field (adj a) f v).val = f x • A.adjoint v.val := by
  have inv : YangMills.conjugateTest (YangMills.conjugateTest f) = f := by
    ext y
    exact star_star (f y)
  apply ext_inner_left ℂ
  intro y
  refine (isClosed_eq (continuous_id.inner continuous_const)
    (continuous_id.inner continuous_const)).closure_subset_iff.mpr ?_ (domain.denseDomain y)
  intro z hz
  let u : fields.domain := ⟨z,hz⟩
  have e := ha a (YangMills.conjugateTest f) u v
  rw [inv,point,inner_smul_left] at e
  have fx : starRingEnd ℂ (YangMills.conjugateTest f x) = f x := star_star (f x)
  rw [fx] at e
  change ⟪u.val,(fields.field (adj a) f v).val⟫_ℂ = ⟪u.val,f x • A.adjoint v.val⟫_ℂ
  rw [inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  exact e.symm

theorem directed_conflict (A : Physical C →L[ℂ] Physical C)
    (twice : ∀ v, A (A v) = 0) (live : A (vacuum C hp) ≠ 0)
    (commute : A (A.adjoint (vacuum C hp)) = A.adjoint (A (vacuum C hp))) : False := by
  let v := vacuum C hp
  have z : A.adjoint (A v) = 0 := by
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [ContinuousLinearMap.adjoint_inner_left]
    have nil : A (A.adjoint (A v)) = 0 := by rw [← commute,twice]
    rw [nil,inner_zero_right]
  apply live
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change ⟪A v,A v⟫_ℂ = 0
  rw [← ContinuousLinearMap.adjoint_inner_right,z,inner_zero_right]

/-- A nonzero directed transition between disjoint history windows
cannot be retained as a bounded point field by any W1-W3 extension.
Only the consumption point is used. No readout there is assumed. -/
theorem transition_point_obstruction {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = vacuum C hp)
    (a : labels.carrier) (x : Momentum) (A : Physical C →L[ℂ] Physical C)
    (point : ∀ f v, (fields.field a f v).val = f x • A v.val)
    (twice : ∀ v, A (A v) = 0) (live : A (vacuum C hp) ≠ 0) :
    ¬ (withFields C hp fields adj rep).Axioms := by
  intro h
  have back := point_adjoint fields adj h.w1.domain h.w1.adjoint a x A point
  have commute := opening_obstruction (hp := hp) x fields adj rep same A A.adjoint
    a (adj a) point back h.w2 h.w3.locality
  exact directed_conflict A twice live commute

variable {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)
    (seq : ℕ → F.ι) (axis : Fin 4) (base : Addr 4) (D : Finset (Addr 4))
    (i : F.ι) (k : ℕ) (M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3)
local notation "Gates" => Gate seq base D F.ell
local notation "point" => position (F.subst i) F.beta k M
local notation "readAt" => portTest J seq axis base D i k M

/-- No free choice of event time. Only the mask is read at arrival.
A directed write and its reverse use the receiver's actual firing date. -/
def endpointGenerators : Set (OperatorTest C) :=
  {T | ∃ a : Gates, T = readAt a.arrival ∨
    (a.arrival.port.atTime < a.consumption.port.atTime ∧
      Disjoint a.left a.right ∧ T = readAt a.consumption)}

local notation "EG" => endpointGenerators J seq axis base D i k M

theorem endpoint_local (cut : ConvexCut D) (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v)
    (causal : Causal (F.subst i) k M) :
    (wordFields hp EG).LocalCommutativity := by
  have sub : EG ⊆ portGenerators J seq axis base D i k M := by
    rintro _ ⟨a,rfl|⟨_,_,rfl⟩⟩
    · exact mem_range_self _
    · exact mem_range_self _
  refine word_local hp _ (locality hp _ ?_)
  intro A ha B hb
  exact port_pair J seq axis base D i k M cut tm causal A (sub ha) B (sub hb)

theorem endpoint_adjoints (onto : Function.Surjective J.embed) : HasAdjoints EG := by
  rintro A ⟨a,rfl|⟨wait,off,rfl⟩⟩
  · refine ⟨readAt a.arrival,⟨a,Or.inl rfl⟩,?_⟩
    intro f x y
    change ⟪f (point a.arrival.port) • a.arrival.actionAt J axis x.val,y.val⟫_ℂ =
      ⟪x.val,starRingEnd ℂ (f (point a.arrival.port)) • a.arrival.actionAt J axis y.val⟫_ℂ
    rw [inner_smul_left,inner_smul_right,a.arrival_apply,a.arrival_apply,
      ← ContinuousLinearMap.adjoint_inner_right,J.selfAdjoint
        (decoded_meas seq (by decide) axis a.cr.isOpen.measurableSet)]
  · refine ⟨readAt a.reverse.consumption,⟨a.reverse,Or.inr ⟨wait,off.symm,rfl⟩⟩,?_⟩
    intro f x y
    change ⟪f (point a.consumption.port) • a.consumption.actionAt J axis x.val,y.val⟫_ℂ =
      ⟪x.val,starRingEnd ℂ (f (point a.consumption.port)) • a.consumption.reverse.actionAt J axis y.val⟫_ℂ
    rw [inner_smul_left,inner_smul_right,a.consumption.reverse_inner J axis onto]

end
end NativePisotInterface
#print axioms NativePisotInterface.transition_point_obstruction
#print axioms NativePisotInterface.endpoint_local
#print axioms NativePisotInterface.endpoint_adjoints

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

local notation "Gates" => Gate seq base D F.ell
local notation "point" => position (F.subst i) F.beta k M
local notation "readAt" => portTest J seq axis base D i k M
local notation "EG" => endpointGenerators J seq axis base D i k M
local notation "EF" => wordFields hp EG
local notation "Ω" => vacuum C hp

def arrivalLabel (a : Gates) : (testLabels EG).carrier :=
  ⟨readAt a.arrival,Submodule.subset_span ⟨a,Or.inl rfl⟩⟩

def consumeLabel (a : Gates) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) : (testLabels EG).carrier :=
  ⟨readAt a.consumption,Submodule.subset_span ⟨a,Or.inr ⟨w,d,rfl⟩⟩⟩

/-- Every point of the second test is strictly in the timelike future
of every point of the first, including the boundaries of both supports. -/
theorem ordered_tests (x y : Momentum) (ht : energy x < energy y)
    (hq : 0 < square (y-x)) :
    ∃ f g : YangMills.TestFunction, f x = 1 ∧ g y = 1 ∧ f y = 0 ∧ g x = 0 ∧
      ∀ p ∈ tsupport f, ∀ q ∈ tsupport g, energy p < energy q ∧ 0 < square (q-p) := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {z : Momentum × Momentum |
      energy z.1 < energy z.2 ∧ 0 < square (z.2-z.1)} :=
    (isOpen_lt (energy_cont.comp continuous_fst) (energy_cont.comp continuous_snd)).inter
      (isOpen_lt continuous_const (cs.comp (continuous_snd.sub continuous_fst)))
  obtain ⟨U,V,ou,xu,ov,yv,pair⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show (x,y) ∈ _ from ⟨ht,hq⟩))
  obtain ⟨f,fx,hf,_⟩ := supported_test x (ou.mem_nhds xu)
  obtain ⟨g,gy,hg,_⟩ := supported_test y (ov.mem_nhds yv)
  have no (p : Momentum) (a : p ∈ U) (b : p ∈ V) : False :=
    (lt_irrefl (energy p)) (pair (show (p,p) ∈ U ×ˢ V from ⟨a,b⟩)).1
  exact ⟨f,g,fx,gy,Classical.byContradiction (fun h => no y (hf (subset_tsupport f h)) yv),
    Classical.byContradiction (fun h => no x xu (hg (subset_tsupport g h))),
    fun p a q b => pair (show (p,q) ∈ U ×ˢ V from ⟨hf a,hg b⟩)⟩

def TimedReading (a : Gates) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) : Prop :=
    let x := point a.arrival.port
    let y := point a.consumption.port
    spatial y = spatial x ∧ time y - time x = F.beta^k *
      (date D F.ell a.port.site - incoming D F.ell a.port.prev a.port.site) ∧
    time x < time y ∧ 0 < square (y-x) ∧
    ∃ f g : YangMills.TestFunction, f x = 1 ∧ g y = 1 ∧ f y = 0 ∧ g x = 0 ∧
      (∀ p ∈ tsupport f, ∀ q ∈ tsupport g, energy p < energy q ∧ 0 < square (q-p)) ∧
      let A := arrivalLabel J seq axis base D i k M a
      let B := consumeLabel J seq axis base D i k M a w d
      ((EF).field B g ((EF).field A f (EF).vacuum)).val ≠ 0 ∧
      ((EF).field A f ((EF).field B g (EF).vacuum)).val = 0

theorem endpoint_response (a : Gates) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    TimedReading J seq axis base D i k M a w d := by
  unfold TimedReading
  intro x y
  obtain ⟨sp,dt,sq⟩ := endpoint_clock a.port (F.subst i) F.beta k M
  have pos : 0 < time y - time x := dt.symm ▸
    mul_pos (pow_pos (zero_lt_one.trans F.pisot.2.1) k) (sub_pos.mpr w)
  have timelike : 0 < square (y-x) := lt_of_lt_of_eq (sq_pos_of_pos pos) sq.symm
  obtain ⟨f,g,hf,hg,fy,gx,sep⟩ := ordered_tests x y (sub_pos.mp pos) timelike
  refine ⟨sp,dt,sub_pos.mp pos,timelike,f,g,hf,hg,fy,gx,sep,?_⟩
  intro A B
  have ea (v : (EF).domain) :
      ((EF).field A f v).val = a.arrival.actionAt J axis v.val := by
    change f x • a.arrival.actionAt J axis v.val = _
    rw [hf,one_smul]
  have eb (v : (EF).domain) :
      ((EF).field B g v).val = a.consumption.actionAt J axis v.val := by
    change g y • a.consumption.actionAt J axis v.val = _
    rw [hg,one_smul]
  rw [ea,eb,ea,eb]
  exact ⟨(a.endpoints J axis d Ω).1.trans_ne live, (a.endpoints J axis d Ω).2.1⟩

/-- This statement allows arbitrary other fields, including continuous
translations of the apparatus and any additional detector outputs. -/
theorem endpoint_conflict (onto : Function.Surjective J.embed)
    (a : Gates) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (incl : ∀ A ∈ EG, ∃ l, ∀ f v, (fields.field l f v).val =
      (A f ⟨v.val,Submodule.mem_top⟩).val)
    (cov : (withFields C hp fields adj rep).W2) :
    ¬ fields.LocalCommutativity := by
  intro loc
  obtain ⟨b,hb⟩ := incl (readAt a.consumption) ⟨a,Or.inr ⟨w,d,rfl⟩⟩
  obtain ⟨c,hc⟩ := incl (readAt a.reverse.consumption)
    ⟨a.reverse,Or.inr ⟨w,d.symm,rfl⟩⟩
  let A := a.consumption.actionAt J axis
  have rev : A.adjoint = a.reverse.consumption.actionAt J axis := by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact a.consumption.reverse_inner J axis onto u v
  apply directed_conflict A (fun v => (a.endpoints J axis d v).2.2) live
  rw [rev]
  exact opening_obstruction (hp := hp) (point a.consumption.port) fields adj rep same
    A (a.reverse.consumption.actionAt J axis) b c hb hc cov loc

end
end NativePisotInterface
#print axioms NativePisotInterface.endpoint_response
#print axioms NativePisotInterface.endpoint_conflict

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

local notation "Gates" => Gate seq base D F.ell
local notation "EG" => endpointGenerators J seq axis base D i k M
local notation "EF" => wordFields hp EG
local notation "Ω" => vacuum C hp

def endpointTheory (onto : Function.Surjective J.embed)
    (rep : Motion → (testLabels EG).carrier ≃ₗ[ℂ] (testLabels EG).carrier) :=
  withFields C hp (EF) (adjointLabels (endpoint_adjoints J seq axis base D i k M onto)) rep

def movedEndpoints (onto : Function.Surjective J.embed) :=
  withFields C hp (wordFields hp (orbitLabels hp EG))
    (adjointLabels (orbit_adjoints hp (endpoint_adjoints J seq axis base D i k M onto)))
    (orbitRep hp EG)

theorem clock_test (onto : Function.Surjective J.embed) (cut : ConvexCut D)
    (tm : ∀ v, time (M v) = F.ell ⬝ᵥ v) (causal : Causal (F.subst i) k M)
    (a : Gates) (w : a.arrival.port.atTime < a.consumption.port.atTime)
    (d : Disjoint a.left a.right) (live : a.actionAt J axis Ω ≠ 0) :
    (∀ rep, let T := endpointTheory J seq axis base D i k M onto rep
            T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.fields.AdjointAxiom T.adjointLabel ∧ T.W3 ∧ ¬ T.W2) ∧
    (let T := movedEndpoints J seq axis base D i k M onto
     T.fields.vacuum.val = Ω ∧ T.W0 ∧ T.fields.AdjointAxiom T.adjointLabel ∧ T.W2 ∧ ¬ T.W3) := by
  have ad := endpoint_adjoints J seq axis base D i k M onto
  have localLaw := endpoint_local J seq axis base D i k M cut tm causal
  constructor
  · intro rep T
    refine ⟨rfl,w0 C hp (EF) (adjointLabels ad) rep rfl,word_adjoint hp ad,⟨localLaw⟩,?_⟩
    intro cov
    apply endpoint_conflict J seq axis base D i k M onto a w d live (EF)
      (adjointLabels ad) rep rfl _ cov localLaw
    intro A hA
    exact ⟨⟨A,Submodule.subset_span hA⟩,fun _ _ => rfl⟩
  · intro T
    have adj := orbit_adjoints hp ad
    have cov := orbit_w2 hp EG (adjointLabels adj)
    refine ⟨rfl,w0 C hp _ (adjointLabels adj) (orbitRep hp EG) rfl,
      word_adjoint hp adj,cov,?_⟩
    intro loc
    apply endpoint_conflict J seq axis base D i k M onto a w d live
      (wordFields hp (orbitLabels hp EG)) (adjointLabels adj) (orbitRep hp EG)
      rfl _ cov loc.locality
    intro A hA
    exact ⟨⟨A,Submodule.subset_span (orbit_contains hp EG hA)⟩,fun _ _ => rfl⟩

/-- Any extension preserving the consumption insertion as a bounded
point field is excluded by the public reconstruction axiom. The arrival
insertion can be omitted altogether in this check. -/
theorem consumption_hierarchy (a : Gates) (d : Disjoint a.left a.right)
    (live : a.actionAt J axis Ω ≠ 0)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω) (l : labels.carrier)
    (read : ∀ f v, (fields.field l f v).val =
      f (position (F.subst i) F.beta k M a.consumption.port) • a.consumption.actionAt J axis v.val)
    {g : YangMills.GaugeGroup} {W : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy W) (idH : H.H = hilbert C) (idL : H.labels = labels)
    (idT : HEq H.theory (withFields C hp fields adj rep)) (order : ℕ → ℕ) :
    ¬ H.Properties order := by
  intro h
  apply transition_point_obstruction fields adj rep same l _ (a.consumption.actionAt J axis)
    read (fun v => (a.endpoints J axis d v).2.2) live
  have transfer : ∀ (space : YangMills.HilbertSpace) (ls : YangMills.FieldLabels)
      (theory : YangMills.WightmanTheory space ls), space = hilbert C → ls = labels →
      HEq theory (withFields C hp fields adj rep) → theory.Axioms →
        (withFields C hp fields adj rep).Axioms := by
    intro space ls theory e q
    subst space
    subst ls
    intro sameT axioms
    exact eq_of_heq sameT ▸ axioms
  exact transfer _ _ H.theory idH idL idT h.reconstruction.axioms

end
end NativePisotInterface
#print axioms NativePisotInterface.clock_test
#print axioms NativePisotInterface.consumption_hierarchy

namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext JointVacuum
open scoped InnerProductSpace Classical Topology
noncomputable section

/-- From one substitution packet to a genuinely delayed receiver. The
cut, the two masks and the Haar state are fixed before varying the depth.
Both timing endpoints are forced by the cut. -/
theorem separated_clock_packet {τ : Subst 4} (hτ : τ.InvertiblePisot) :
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
          (w : a.arrival.port.atTime < a.consumption.port.atTime)
          (d : Disjoint a.left a.right),
          ConvexCut D ∧ a.port.prev = base ∧ Edge base a.port.site ∧
          ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] Event 3, Function.Injective M ∧
          (∀ v, time (M v) = family.ell ⬝ᵥ v) ∧
          ∀ᶠ k in atTop, TimedReading K seq axis base D i k M a w d ∧
            (∀ rep, let T := endpointTheory K seq axis base D i k M onto rep
                    T.fields.vacuum.val = vacuum B pos ∧ T.W0 ∧
                    T.fields.AdjointAxiom T.adjointLabel ∧ T.W3 ∧ ¬ T.W2) ∧
            (let T := movedEndpoints K seq axis base D i k M onto
             T.fields.vacuum.val = vacuum B pos ∧ T.W0 ∧
             T.fields.AdjointAxiom T.adjointLabel ∧ T.W2 ∧ ¬ T.W3) := by
  obtain ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,_⟩ := two_clock_packet hτ
  let := nodeFintype fin
  let := Classical.decEq (Node τ β ℓ)
  refine ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,?_⟩
  intro seq axis base i
  obtain ⟨D,a,cut,prev,edge,w,d,live⟩ := Gate.delayed_transition K axis seq base
  obtain ⟨M,inj,tm,_,ev⟩ := strict_chart (stationary hτ p len) i
  refine ⟨D,a,w,d,cut,prev,edge,M,inj,tm,ev.mono ?_⟩
  intro k hk
  exact ⟨endpoint_response K seq axis base D i k M a w d live,
    clock_test K seq axis base D i k M onto cut tm hk.1 a w d live⟩

end
end NativePisotInterface
#print axioms NativePisotInterface.separated_clock_packet
