import Foundations.Substitutions.YangMills.PisotCovariance
import research.PisotSpacetimeInterface
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open scoped InnerProductSpace
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

/-- The public spacetime action accepts any label representation supplied
on these same coordinates. The state and test actions are fixed. -/
def spacetimeAction (hp : 0 < massGap C) (labels : YangMills.FieldLabels)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier) :
    YangMills.PoincareAction (hilbert C) labels where
  Symmetry := Motion
  onStates := action C hp
  onLabels := rep
  onTests := testMove
  pureTranslation := slide
  identity := action_one C hp
  composition := action_mul C hp
  unitary := action_unit C hp
  stronglyContinuous := action_cont C hp
  coordinates := Spectral.coordinates
  identityCoordinates := ⟨rfl,rfl⟩
  productCoordinates _ _ := ⟨rfl,rfl⟩
  translationCoordinates _ := ⟨rfl,rfl⟩
  pullback := test_formula
  translationZero := rfl
  translationAdd := slide_add

theorem spacetime_compatible (hp : 0 < massGap C) (labels : YangMills.FieldLabels)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier) (t : YangMills.Spacetime) :
    let U := spacetimeAction C hp labels rep
    U.onStates (U.pureTranslation t) = (translations C).operator t :=
  slide_action C hp t

variable {labels : YangMills.FieldLabels}
    (hp : 0 < massGap C)
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)

/-- Install the native operators once. The field domain, adjoint on labels
and label action are inputs, with no field axioms used for the spectrum. -/
def withFields : YangMills.WightmanTheory (hilbert C) labels where
  fields := fields
  adjointLabel := adj
  translations := translations C
  energyMomentum := momentumMeasure C
  poincare := spacetimeAction C hp labels rep
  translationCompatibility := spacetime_compatible C hp labels rep

theorem w0 (same : fields.vacuum.val = (vacuum C hp : (hilbert C).carrier)) :
    (withFields C hp fields adj rep).W0 where
  spectralRepresentation := representation (law C)
  positiveEnergy := positive_energy C
  uniqueVacuum x fixed := by
    change ∃ c : ℂ, c • fields.vacuum.val = x
    rw [same]
    exact vacuum_unique C hp x fixed

theorem invariantVacuum (same : fields.vacuum.val = (vacuum C hp : (hilbert C).carrier))
    (a : Motion) :
    (withFields C hp fields adj rep).poincare.onStates a
      (withFields C hp fields adj rep).fields.vacuum.val =
      (withFields C hp fields adj rep).fields.vacuum.val := by
  change (action C hp a) fields.vacuum.val = fields.vacuum.val
  rw [same]
  exact action_vacuum C hp a

theorem field_gap :
    let T := withFields C hp fields adj rep
    ∃ Δ : ℝ, Δ = massGap C ∧ 0 < Δ ∧ ∀ state : (hilbert C).carrier,
      inner ℂ T.fields.vacuum.1 state = 0 →
      T.energyMomentum.projection {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
        p ≠ 0 ∧ YangMills.minkowskiSquare p < Δ^2} state = 0 := by
  intro T
  exact ⟨massGap C,rfl,hp,fun state _ =>
    DFunLike.congr_fun (zero_projection C _ hp.le le_rfl) state⟩

end
end NativePisotInterface

#print axioms NativePisotInterface.spacetimeAction
#print axioms NativePisotInterface.spacetime_compatible
#print axioms NativePisotInterface.w0
#print axioms NativePisotInterface.invariantVacuum
#print axioms NativePisotInterface.field_gap

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution LorentzChart CausalSectors
open scoped InnerProductSpace
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] (pos : 0 < massGap C)

def onFull (a : Motion) : Module.End ℂ (Full C) :=
  (action C pos a).toLinearMap.restrict (fun _ _ => Submodule.mem_top)

def transport (a : Motion) : Module.End ℂ (OperatorTest C) where
  toFun A := {
    toFun := fun f => (onFull pos a).comp ((A (testMove a⁻¹ f)).comp (onFull pos a⁻¹))
    map_add' := by
      intro f g
      apply LinearMap.ext
      intro v
      change onFull pos a (A (tests a⁻¹ (f+g)) (onFull pos a⁻¹ v)) = _
      rw [map_add,map_add,LinearMap.add_apply,map_add]
      rfl
    map_smul' := by
      intro z f
      apply LinearMap.ext
      intro v
      change onFull pos a (A (tests a⁻¹ (z • f)) (onFull pos a⁻¹ v)) = _
      rw [map_smul,map_smul,LinearMap.smul_apply,map_smul]
      rfl }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    exact map_add (onFull pos a) (A (testMove a⁻¹ f) (onFull pos a⁻¹ v))
      (B (testMove a⁻¹ f) (onFull pos a⁻¹ v))
  map_smul' := by
    intro z A
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    exact map_smul (onFull pos a) z (A (testMove a⁻¹ f) (onFull pos a⁻¹ v))

theorem onFull_mul (a b : Motion) (v : Full C) :
    onFull pos (a*b) v = onFull pos a (onFull pos b v) :=
  Subtype.ext (DFunLike.congr_fun (action_mul C pos a b) v.val)

theorem onFull_one (v : Full C) : onFull pos 1 v = v :=
  Subtype.ext (DFunLike.congr_fun (action_one C pos) v.val)

theorem transport_apply (a : Motion) (A : OperatorTest C) (f : YangMills.TestFunction)
    (v : Full C) :
    transport pos a A f v = onFull pos a (A (testMove a⁻¹ f) (onFull pos a⁻¹ v)) := rfl

theorem transport_mul (a b : Motion) (A : OperatorTest C) :
    transport pos (a*b) A = transport pos a (transport pos b A) := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  rw [transport_apply,transport_apply,transport_apply,mul_inv_rev,
    test_mul,onFull_mul,onFull_mul]

theorem transport_one (A : OperatorTest C) : transport pos 1 A = A := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro v
  rw [transport_apply,inv_one,test_one,onFull_one,onFull_one]

theorem transport_covariant (a : Motion) (A : OperatorTest C) (f : YangMills.TestFunction)
    (v : Full C) :
    onFull pos a (A f v) = transport pos a A (testMove a f) (onFull pos a v) := by
  rw [transport_apply,← test_mul,← onFull_mul,inv_mul_cancel,test_one,onFull_one]

variable (S : Set (OperatorTest C))

def orbitLabels : Set (OperatorTest C) := {B | ∃ a A, A ∈ S ∧ transport pos a A = B}

theorem orbit_contains : S ⊆ orbitLabels pos S :=
  fun A h => ⟨1,A,h,transport_one pos A⟩

theorem orbit_maps (a : Motion) (A : OperatorTest C) (h : A ∈ Submodule.span ℂ (orbitLabels pos S)) :
    transport pos a A ∈ Submodule.span ℂ (orbitLabels pos S) := by
  induction h using Submodule.span_induction with
  | mem B h =>
    obtain ⟨b,A,hA,rfl⟩ := h
    exact Submodule.subset_span ⟨a*b,A,hA,transport_mul pos a b A⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h j => rw [map_add]; exact Submodule.add_mem _ h j
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

abbrev Orbit (pos : 0 < massGap C) (S : Set (OperatorTest C)) :=
  (testLabels (orbitLabels pos S)).carrier

def orbitRep (a : Motion) : Orbit pos S ≃ₗ[ℂ] Orbit pos S where
  toFun A := ⟨transport pos a A.val,orbit_maps pos S a _ A.property⟩
  invFun A := ⟨transport pos a⁻¹ A.val,orbit_maps pos S a⁻¹ _ A.property⟩
  left_inv A := by
    apply Subtype.ext
    change transport pos a⁻¹ (transport pos a A.val) = _
    rw [← transport_mul,inv_mul_cancel,transport_one]
  right_inv A := by
    apply Subtype.ext
    change transport pos a (transport pos a⁻¹ A.val) = _
    rw [← transport_mul,mul_inv_cancel,transport_one]
  map_add' A B := Subtype.ext (map_add (transport pos a) A.val B.val)
  map_smul' z A := Subtype.ext (map_smul (transport pos a) z A.val)


theorem orbit_stable (a : Motion) (v : Physical C) (hv : v ∈ wordDomain pos (orbitLabels pos S)) :
    action C pos a v ∈ wordDomain pos (orbitLabels pos S) := by
  let T := orbitLabels pos S
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    induction w with
    | nil =>
      change action C pos a (vacuum C pos) ∈ _
      rw [action_vacuum]
      exact Submodule.subset_span ⟨[],rfl⟩
    | cons l w ih =>
      let y := (fieldSystem pos T).vector w
      have e := congrArg (fun u : Full C => u.val)
        (transport_covariant pos a l.1.val l.2 y)
      change (onFull pos a (l.1.val l.2 y)).val ∈ _
      rw [e]
      exact word_invariant pos T (orbitRep pos S a l.1) (testMove a l.2)
        (action C pos a y.val) ih
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h j => rw [map_add]; exact Submodule.add_mem _ h j
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem orbit_w2 (adj : Orbit pos S →ₛₗ[starRingEnd ℂ] Orbit pos S) :
    (withFields C pos (wordFields pos (orbitLabels pos S)) adj (orbitRep pos S)).W2 where
  labelIdentity A := Subtype.ext (transport_one pos A.val)
  labelComposition a b A := Subtype.ext (transport_mul pos a b A.val)
  domainInvariant a := fun x hx => orbit_stable pos S a x hx
  vacuumInvariant a := action_vacuum C pos a
  fieldCovariance a A f v := congrArg (fun u : Full C => u.val)
    (transport_covariant pos a A.val f (ambient pos (orbitLabels pos S) v))

theorem orbit_larger :
    wordDomain pos S ≤ wordDomain pos (orbitLabels pos S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction w with
  | nil => exact Submodule.subset_span ⟨[],rfl⟩
  | cons a w ih =>
    let label : Orbit pos S := ⟨a.1.val,Submodule.span_mono (orbit_contains pos S) a.1.property⟩
    exact word_invariant pos (orbitLabels pos S) label a.2 _ ih

theorem orbit_domain (h : (wordFields pos S).DomainAxioms)
    (cont : ∀ A ∈ S, ∀ v : Full C, Continuous fun f => (A f v).val) :
    (wordFields pos (orbitLabels pos S)).DomainAxioms where
  normalizedVacuum := vacuum_unit C pos
  denseDomain := Dense.mono (orbit_larger pos S) h.denseDomain
  cyclicVacuum := word_cyclic pos _
  tempered A v := by
    let x := ambient pos (orbitLabels pos S) v
    change Continuous (fun f => (A.val f x).val)
    have mem := A.property
    generalize A.val = B at *
    induction mem using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨a,D,hD,rfl⟩ := hb
      exact (action C pos a).continuous.comp
        ((cont D hD (onFull pos a⁻¹ x)).comp (tests a⁻¹).continuous)
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

variable {ι : Type} {P : ι → Probe 4}

theorem covariant_domain [Countable ι] (G : FaceOracle.Field 4)
    (cut : FaceOracle.Cut 4) (b : Fin 4) (i : ι) (face : P i = faceRead cut b) :
    ∃ R : Realization C P pos G, ∀ place : Addr 4 → YangMills.Spacetime,
      let base := generators R id place
      let fields := wordFields pos (orbitLabels pos base)
      fields.DomainAxioms ∧
      ∀ adj : Orbit pos base →ₛₗ[starRingEnd ℂ] Orbit pos base,
        (withFields C pos fields adj (orbitRep pos base)).W2 := by
  obtain ⟨R,h⟩ := native_domain pos G cut b i face
  refine ⟨R,fun place => ⟨orbit_domain pos _ (h place) ?_,orbit_w2 pos _⟩⟩
  intro A hA v
  exact tempered_generators R id place ⟨A,Submodule.subset_span hA⟩ v

end
end NativePisotInterface

#print axioms NativePisotInterface.orbit_w2
#print axioms NativePisotInterface.covariant_domain

namespace NativePisotInterface
open MeasureTheory Set Filter Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution LorentzChart CausalSectors
open scoped InnerProductSpace Topology
noncomputable section

theorem supported_test (x : Momentum) {s : Set Momentum} (hs : s ∈ 𝓝 x) :
    ∃ f : YangMills.TestFunction, f x = 1 ∧ tsupport f ⊆ s ∧
      tsupport (YangMills.conjugateTest f) ⊆ s := by
  obtain ⟨r,h,hc,hd,_,hx⟩ := exists_contDiff_tsupport_subset (n := ⊤) hs
  let f := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  have z (y : Momentum) (hy : r y = 0) : f y = 0 :=
    (congrArg Complex.ofReal hy).trans Complex.ofReal_zero
  refine ⟨f,(congrArg Complex.ofReal hx).trans Complex.ofReal_one,?_,?_⟩
  · exact (closure_mono (show Function.support f ⊆ Function.support r from
      fun y hy h0 => hy (z y h0))).trans h
  · apply Subset.trans (closure_mono _) h
    intro y hy h0
    apply hy
    change star (f y) = 0
    rw [z y h0,star_zero]

theorem spaced_tests (x t : Momentum) (ht : square t < 0) :
    ∃ f g : YangMills.TestFunction, f x = 1 ∧ g (x+t) = 1 ∧
      YangMills.FieldSystem.SpacelikeSeparated (YangMills.conjugateTest f) g := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.2 - p.1) < 0} :=
    isOpen_lt (cs.comp (continuous_snd.sub continuous_fst)) continuous_const
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp
    (op.mem_nhds (show (x,x+t) ∈ _ from by change square (x+t-x) < 0; rwa [add_sub_cancel_left]))
  obtain ⟨f,fx,_,hf⟩ := supported_test x hu
  obtain ⟨g,gx,hg,_⟩ := supported_test (x+t) hv
  refine ⟨f,g,fx,gx,fun a ha b hb => ?_⟩
  have m : square (b-a) < 0 := h (show (a,b) ∈ U ×ˢ V from ⟨hf ha,hg hb⟩)
  change LorentzChart.minkowskiSquare (d := 3) (a-b) < 0
  rw [← neg_sub, LorentzChart.minkowskiSquare_neg]
  exact m

theorem close_spacelike : (0 : Momentum) ∈ closure {t | square t < 0} := by
  let u : Momentum := EuclideanSpace.single 0 (1 : ℝ)
  have hz : energy u = 0 := by
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.last 3) = 0
    simp [Fin.last]
  have hn : space u ≠ 0 := by
    intro h
    have e := congrArg (fun z : Spatial => z 0) h
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.castSucc (0 : Fin 3)) = 0 at e
    simp at e
  have cont : Continuous (fun r : ℝ => r • u) := continuous_id.smul continuous_const
  have incl : Set.MapsTo (fun r : ℝ => r • u) (Ioi 0) {t | square t < 0} := by
    intro r hr
    change (r * energy u)^2 - ‖r • space u‖^2 < 0
    rw [hz,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
    exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (ne_of_gt hr) hn)))
  have a := incl.closure cont (show (0:ℝ) ∈ closure (Ioi 0) by simp)
  simpa only [zero_smul] using a


variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {ι : Type} {P : ι → Probe 4} {F : FaceOracle.Field 4}

def pointLabel (R : Realization C P hp F) (place : Addr 4 → Momentum)
    (i : ι) (x : Addr 4) : Orbit hp (generators R id place) :=
  ⟨testOperator R i {x} place,Submodule.subset_span
    (orbit_contains hp (generators R id place) ⟨(i,{x}),rfl⟩)⟩

theorem point_apply (R : Realization C P hp F) (place : Addr 4 → Momentum)
    (i : ι) (x : Addr 4) (f : YangMills.TestFunction) (hf : f (place x) = 1)
    (v : Full C) : ((pointLabel R place i x).val f v).val = R.operator i x v.val := by
  change R.smeared i {x} place (d := 3) f v.val = _
  rw [Realization.smeared,Finset.sum_singleton,hf,one_smul]

theorem translated_point (R : Realization C P hp F) (place : Addr 4 → Momentum)
    (i : ι) (x : Addr 4) (g : YangMills.TestFunction) (t : Momentum)
    (hg : g (place x + t) = 1) :
    let S := generators R id place
    let fields := wordFields hp (orbitLabels hp S)
    let a := orbitRep hp S (slide t) (pointLabel R place i x)
    (fields.field a g fields.vacuum).val =
      translation (law C) t (R.operator i x (vacuum C hp)) := by
  intro S fields a
  have eg : testMove (slide t)⁻¹ g (place x) = 1 := by
    rw [test_formula]
    change g (((((1 : Frameˣ)⁻¹)⁻¹).val) (place x - -(((1 : Frameˣ)⁻¹).val t))) = 1
    rw [inv_one,inv_one,sub_neg_eq_add]
    exact hg
  let v : Full C := ⟨vacuum C hp,Submodule.mem_top⟩
  have fixed : onFull hp (slide t)⁻¹ v = v := Subtype.ext (action_vacuum C hp _)
  change (transport hp (slide t) (pointLabel R place i x).val g v).val = _
  rw [transport_apply,fixed]
  change action C hp (slide t) (((pointLabel R place i x).val (testMove (slide t)⁻¹ g) v).val) = _
  rw [point_apply R place i x _ eg,slide_action]

/-- The vacuum response at a deterministic face read is a left eigenfunctional
on the original dense word space. A Hilbert adjoint has a forced vacuum value. -/
theorem forced_adjoint (R : Realization C P hp F) (dr : DenseRange R.encode)
    (place : Addr 4 → Momentum) (i : ι) (x : Addr 4) (c : ℂ)
    (ev : ∀ v, ⟪vacuum C hp,R.operator i x (R.encode v)⟫_ℂ = c * v.val F)
    (f : YangMills.TestFunction) (hf : f (place x) = 1)
    (adj : Orbit hp (generators R id place) →ₛₗ[starRingEnd ℂ] Orbit hp (generators R id place))
    (ha : (wordFields hp (orbitLabels hp (generators R id place))).AdjointAxiom adj) :
    let fields := wordFields hp (orbitLabels hp (generators R id place))
    fields.field (adj (pointLabel R place i x)) (YangMills.conjugateTest f) fields.vacuum =
      (starRingEnd ℂ c) • fields.vacuum := by
  intro fields
  apply Subtype.ext
  apply ext_inner_left ℂ
  intro y
  refine dr.induction_on y ?_ ?_
  · exact isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  intro v
  have mem := orbit_larger hp (generators R id place)
    (encoded_words R place (Set.mem_range_self v))
  let u : fields.domain := ⟨R.encode v,mem⟩
  have eq := ha (pointLabel R place i x) f u fields.vacuum
  have hit : (fields.field (pointLabel R place i x) f u).val = R.operator i x (R.encode v) :=
    point_apply R place i x f hf (ambient hp _ u)
  change ⟪u.val,(fields.field (adj (pointLabel R place i x)) (YangMills.conjugateTest f) fields.vacuum).val⟫_ℂ =
    ⟪R.encode v,(starRingEnd ℂ c) • vacuum C hp⟫_ℂ
  rw [← eq,hit,inner_smul_right]
  change ⟪R.operator i x (R.encode v),vacuum C hp⟫_ℂ = _
  rw [← inner_conj_symm,ev,map_mul,← R.evaluate v,inner_conj_symm]


theorem point_vacuum (R : Realization C P hp F) (dr : DenseRange R.encode)
    (place : Addr 4 → Momentum) (i : ι) (x : Addr 4) (c : ℂ)
    (ev : ∀ v, ⟪vacuum C hp,R.operator i x (R.encode v)⟫_ℂ = c * v.val F)
    (adj : Orbit hp (generators R id place) →ₛₗ[starRingEnd ℂ] Orbit hp (generators R id place))
    (ha : (wordFields hp (orbitLabels hp (generators R id place))).AdjointAxiom adj)
    (hl : (wordFields hp (orbitLabels hp (generators R id place))).LocalCommutativity) :
    R.operator i x (vacuum C hp) = c • vacuum C hp := by
  let Ω := vacuum C hp
  let v := R.operator i x Ω
  let fields := wordFields hp (orbitLabels hp (generators R id place))
  let a := pointLabel R place i x
  have vanish (t : Momentum) (ht : square t < 0) :
      ⟪v - c • Ω,translation (law C) t v⟫_ℂ = 0 := by
    obtain ⟨f,g,hf,hg,sep⟩ := spaced_tests (place x) t ht
    let b := orbitRep hp (generators R id place) (slide t) a
    let u := fields.field b g fields.vacuum
    have first : (fields.field a f fields.vacuum).val = v :=
      point_apply R place i x f hf (ambient hp _ fields.vacuum)
    have second : u.val = translation (law C) t v := translated_point R place i x g t hg
    have eq : ⟪v,u.val⟫_ℂ = ⟪Ω, (fields.field (adj a) (YangMills.conjugateTest f) u).val⟫_ℂ :=
      first ▸ ha a f fields.vacuum u
    have swap : fields.field (adj a) (YangMills.conjugateTest f) u =
        (starRingEnd ℂ c) • u := by
      exact (hl (adj a) b _ _ sep fields.vacuum).trans
        (by rw [forced_adjoint R dr place i x c ev f hf adj ha,map_smul])
    rw [← second,inner_sub_left,eq,swap,inner_smul_left]
    change ⟪Ω,starRingEnd ℂ c • u.val⟫_ℂ - _ = 0
    rw [inner_smul_right,sub_self]
  have closed : IsClosed {t | ⟪v - c • Ω, translation (law C) t v⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner (strong (law C) v)) continuous_const
  have z : ⟪v - c • Ω,translation (law C) 0 v⟫_ℂ = 0 :=
    closed.closure_subset_iff.mpr (fun t h => vanish t h) close_spacelike
  rw [translation_zero,ContinuousLinearMap.id_apply] at z
  have proj : ⟪Ω,v⟫_ℂ = c := by
    have e := ev (unitResponse P)
    rw [R.initial] at e
    exact e.trans (mul_one c)
  have zz : ⟪Ω,v - c • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right,proj,inner_smul_right,inner_self_eq_norm_sq_to_K,
      show ‖Ω‖ = 1 from vacuum_unit C hp,RCLike.ofReal_one,one_pow,mul_one,sub_self]
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change ⟪v - c • Ω,v - c • Ω⟫_ℂ = 0
  rw [inner_sub_right,z,inner_smul_right,inner_eq_zero_symm.mp zz,mul_zero,sub_self]


/-- A single deterministic face read is incompatible with both the
public adjoint identity and locality across all translated tests.
The statement concerns this realization of the field, not the mass law. -/
theorem face_obstruction (R : Realization C P hp F) (dr : DenseRange R.encode)
    (place : Addr 4 → Momentum) (cut : FaceOracle.Cut 4) (b : Fin 4)
    (i : ι) (hi : P i = faceRead cut b)
    (adj : Orbit hp (generators R id place) →ₛₗ[starRingEnd ℂ] Orbit hp (generators R id place)) :
    let fields := wordFields hp (orbitLabels hp (generators R id place))
    ¬ (fields.AdjointAxiom adj ∧ fields.LocalCommutativity) := by
  intro fields pair
  let x : Addr 4 := 0
  let c : ℂ := if (F x b).isSome then 1 else 0
  have ev (v : cyclic P) :
      ⟪vacuum C hp,R.operator i x (R.encode v)⟫_ℂ = c * v.val F := by
    rw [R.intertwine,R.evaluate]
    change (P i).weight ((P i).out F x) * v.val ((P i).write x F) = _
    rw [hi]
    change c * v.val (Function.update F x (F x)) = _
    rw [Function.update_eq_self]
  have scalar := point_vacuum R dr place i x c ev adj pair.1 pair.2
  rw [← R.initial,R.intertwine,← map_smul R.encode] at scalar
  have eq := congrArg R.decode scalar
  rw [R.recover,R.recover] at eq
  have constant (G : FaceOracle.Field 4) : (if (G x b).isSome then (1:ℂ) else 0) = c := by
    have e := congrArg (fun v : cyclic P => v.val G) eq
    change (P i).weight ((P i).out G x) * 1 = c * 1 at e
    rw [hi,mul_one,mul_one] at e
    exact e
  have zero : (0:ℂ) = c := constant (fun _ _ => none)
  have one : (1:ℂ) = c := constant (fun y j => some ⟨y,j,[]⟩)
  exact zero_ne_one (zero.trans one.symm)

end
end NativePisotInterface

#print axioms NativePisotInterface.forced_adjoint
#print axioms NativePisotInterface.point_vacuum
#print axioms NativePisotInterface.face_obstruction

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution LorentzChart CausalSectors
open PisotSpec PisotSpec.Subst
open scoped InnerProductSpace
noncomputable section
variable {ι : Type} [Countable ι]

/-- The original D+1 insertions at a common spectral cut, plus a path
reading for each letter of the very same substitution. -/
def indexedProbes {σ : Subst 4} (hσ : σ.InvertiblePisot) (I : ι → Insertion 4)
    (k : ℕ) (j : Fin 4 ⊕ ι) : Probe 4 :=
  modeFamily (d := 3) hσ (Sum.elim (pathInsertion σ.img) I) (k,j)

theorem realized_paths {σ : Subst 4} (hσ : σ.InvertiblePisot)
    (I : ι → Insertion 4) (G : FaceOracle.Field 4) (k : ℕ)
    {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] (hp : 0 < massGap C) :
    ∃ R : Realization C (indexedProbes hσ I k) hp G, DenseRange R.encode ∧
      ∀ place : Addr 4 → YangMills.Spacetime,
      let base := generators R id place
      let fields := wordFields hp (orbitLabels hp base)
      fields.DomainAxioms ∧
      ∀ adj : Orbit hp base →ₛₗ[starRingEnd ℂ] Orbit hp base,
        let T := withFields C hp fields adj (orbitRep hp base)
        T.W0 ∧ T.W2 := by
  have ne := σ.img_ne_nil hσ.1 0
  obtain ⟨a,w,hs⟩ := List.exists_cons_of_ne_nil ne
  let P := indexedProbes hσ I k
  let cut := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
  obtain ⟨R,dr⟩ := dense_realization C hp P G
    (path_rank P G cut σ.img 0 a w hs (Sum.inl 0) rfl)
  refine ⟨R,dr,fun place => ?_⟩
  let S := generators R id place
  have base : (wordFields hp S).DomainAxioms :=
    ⟨vacuum_unit C hp,dense_words R dr place,word_cyclic hp _,word_tempered R id place⟩
  refine ⟨orbit_domain hp S base ?_,fun adj => ⟨w0 C hp _ adj _ rfl,orbit_w2 hp S adj⟩⟩
  intro A hA v
  exact tempered_generators R id place ⟨A,Submodule.subset_span hA⟩ v

/-- Read the positive gap, dense cyclic domain and field covariance on
one Hilbert space from the same substitution packet, at every cut. -/
theorem native_covariant_packet {σ : Subst 4} (hσ : σ.InvertiblePisot)
    (I : ι → Insertion 4) (G : FaceOracle.Field 4) :
    ∃ (β : ℝ) (ℓ : Fin 4 → ℝ) (hb : 1 ≤ β)
      (finite : {o : Overlap 4 | σ.RealOverlap β ℓ o}.Finite)
      (len : σ.LengthVec β ℓ),
      letI := nodeFintype finite
      letI := Classical.decEq (Node σ β ℓ)
      let B := packet hb finite len
      ∃ (_ : Nonempty B.NC) (hp : 0 < massGap B),
        (∀ r : ℝ, 0 ≤ r → ((momentumMeasure B).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        ∀ k, ∃ R : Realization B (indexedProbes hσ I k) hp G, DenseRange R.encode ∧
          ∀ place : Addr 4 → YangMills.Spacetime,
          let base := generators R id place
          let fields := wordFields hp (orbitLabels hp base)
          fields.DomainAxioms ∧
          ∀ adj : Orbit hp base →ₛₗ[starRingEnd ℂ] Orbit hp base,
            let T := withFields B hp fields adj (orbitRep hp base)
            T.W0 ∧ T.W2 := by
  obtain ⟨β,ℓ,hb,fin,len,ne,_,_,_,_,_,_,_,hp,_,_,_,_,_,_,sharp,_⟩ :=
    pisot_spacetime_local (d := 3) (by decide) hσ
  let := nodeFintype fin
  let := Classical.decEq (Node σ β ℓ)
  exact ⟨β,ℓ,hb,fin,len,ne,hp,sharp,fun k => realized_paths hσ I G k hp⟩

end
end NativePisotInterface

#print axioms NativePisotInterface.native_covariant_packet

namespace NativePisotInterface
open Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Evolution LorentzChart CausalSectors
open PisotSpec PisotSpec.Subst
open scoped InnerProductSpace
noncomputable section

/-- Both ends of a fixed column can be placed beyond any finite seed. -/
theorem missing_hit (I : FaceOracle.Seed 4) (closed : I.closed = true)
    (u : List (FaceOracle.Rule 4)) (a : Fin 4) :
    ∃ x, (FaceOracle.compile 4 u).read I.below x a = none := by
  let c := (FaceOracle.compile 4 u).col a
  let x : ℕ → Addr 4 := fun j i => (j : ℤ) + |c i|
  let y : ℕ → Addr 4 := fun j => FaceOracle.minus (x j) c
  have ix : Function.Injective x :=
    fun _ _ e => Int.ofNat_inj.mp (add_right_cancel (congrFun e a))
  have iy : Function.Injective y := by
    intro j k h
    apply ix
    funext i
    exact sub_left_inj.mp (congrFun h i)
  let cells := FaceOracle.vector 4 '' {w | w ∈ I.cells}
  have fin : cells.Finite := I.cells.finite_toSet.image _
  obtain ⟨j,hj⟩ := ((fin.preimage ix.injOn).union (fin.preimage iy.injOn)).exists_notMem
  have outside (z : Addr 4) (nn : ∀ i, 0 ≤ z i) (off : z ∉ cells) : I.below z = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [FaceOracle.Seed.below,Bool.or_eq_true] at h
    rcases h with neg | mem
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp neg
      exact (nn i).not_gt (of_decide_eq_true hi)
    exact off ⟨FaceOracle.coordList z,List.contains_iff_mem.mp mem,by
      funext i; fin_cases i <;> rfl⟩
  have hx := outside (x j) (fun i => add_nonneg (Int.natCast_nonneg j) (abs_nonneg _))
    (fun h => hj (Or.inl h))
  have hy := outside (y j) (fun i => sub_nonneg.mpr
    ((le_abs_self (c i)).trans (le_add_of_nonneg_left (Int.natCast_nonneg j)))) (fun h => hj (Or.inr h))
  have ok := FaceOracle.compile_correct u
  have low := FaceOracle.closed_lower I closed
  refine ⟨x j,?_⟩
  rw [ok.read_eq _ low _ _ hx]
  have none := FaceOracle.scan_some low (x j) (FaceOracle.unfolded 4 u a) hx
  rw [ok.end_eq,hy] at none
  cases h : FaceOracle.scan I.below (x j) (FaceOracle.unfolded 4 u a) with
  | none => rfl
  | some _ => rw [h] at none; contradiction

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {ι : Type} {σ : Subst 4}

/-- On a missing input the path insertion has zero left vacuum reading
for every vector. It still creates a nonzero vector because the response
encoding is injective on actual ordered amplitudes. -/
theorem path_obstruction (hσ : σ.InvertiblePisot) (I : ι → Insertion 4)
    (k : ℕ) (seed : FaceOracle.Seed 4) (closed : seed.closed = true)
    (u : List (FaceOracle.Rule 4))
    (R : Realization C (indexedProbes hσ I k) hp ((FaceOracle.compile 4 u).read seed.below))
    (dr : DenseRange R.encode) (place : Addr 4 → Momentum)
    (adj : Orbit hp (generators R id place) →ₛₗ[starRingEnd ℂ] Orbit hp (generators R id place)) :
    let fields := wordFields hp (orbitLabels hp (generators R id place))
    ¬ (withFields C hp fields adj (orbitRep hp (generators R id place))).Axioms := by
  intro fields axioms
  obtain ⟨a,w,hs⟩ := List.exists_cons_of_ne_nil (σ.img_ne_nil hσ.1 0)
  obtain ⟨x,hx⟩ := missing_hit seed closed u a
  let P := indexedProbes hσ I k
  let i : Fin 4 ⊕ ι := Sum.inl 0
  let F := (FaceOracle.compile 4 u).read seed.below
  let cut := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
  have read (G : FaceOracle.Field 4) : (P i).out G x 0 =
      (G x a).map (FaceOracle.Hit.enter 0) := by
    change FaceOracle.seek ⟨cut.col,fun _ => G⟩ (fun _ => true) x 0 (σ.img 0) = _
    rw [hs,FaceOracle.seek]
    rfl
  have weight (G : FaceOracle.Field 4) : (P i).weight ((P i).out G x) =
      (((G x a).map (FaceOracle.Hit.enter 0)).map (fun h => (h.path.length : ℂ))).getD 0 := by
    rw [← read]
    rfl
  have ev (v : cyclic P) : ⟪vacuum C hp,R.operator i x (R.encode v)⟫_ℂ = (0:ℂ) * v.val F := by
    rw [R.intertwine,R.evaluate]
    change (P i).weight ((P i).out F x) * v.val ((P i).write x F) = _
    rw [weight,show F x a = none from hx]
    exact (zero_mul _).trans (zero_mul _).symm
  have z := point_vacuum R dr place i x 0 ev adj axioms.w1.adjoint axioms.w3.locality
  rw [zero_smul,← R.initial,R.intertwine] at z
  have eq := congrArg R.decode z
  rw [R.recover,map_zero] at eq
  let G : FaceOracle.Field 4 := fun y j => some ⟨y,j,[]⟩
  have e := congrArg (fun v : cyclic P => v.val G) eq
  change (P i).weight ((P i).out G x) * 1 = 0 at e
  rw [weight] at e
  simp [G,FaceOracle.Hit.enter] at e

end
end NativePisotInterface

#print axioms NativePisotInterface.path_obstruction
