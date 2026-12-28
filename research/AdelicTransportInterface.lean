import Foundations.Substitutions.YangMills.AdelicTransport
import research.AdelicHistoryInterface

/-! The phase observables use the original JointVacuum. The public
field action below contains no sampled sharp history projections. -/
namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)

local notation "Obs" => ContinuousMap (GroupSpace (canonicalCtx F)) ℂ
local notation "ρ" => Direct.lift F 0

def phaseTest (a : Obs) : OperatorTest C where
  toFun f := (Direct.field J (Direct.sample ρ a f)).toLinearMap.restrict
    (p := Full C) (q := Full C) (fun _ _ => Submodule.mem_top)
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact map_add ((Direct.fieldOn J v.val).toLinearMap.comp (Direct.sample ρ a)) f g
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact map_smul ((Direct.fieldOn J v.val).toLinearMap.comp (Direct.sample ρ a)) c f

def phaseGenerators : Set (OperatorTest C) := range (phaseTest J)

theorem phase_adjoint : HasAdjoints (phaseGenerators J) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨_,Set.mem_range_self (star a),?_⟩
  intro f x y
  change ⟪Direct.field J (Direct.sample ρ a f) x.val,y.val⟫_ℂ =
    ⟪x.val,Direct.field J (Direct.sample ρ (star a) (YangMills.conjugateTest f)) y.val⟫_ℂ
  rw [Direct.field_adjoint, Direct.sample_star _ _ f _ (fun _ => rfl)]

def phaseFields := wordFields hp (phaseGenerators J)

theorem phase_exchange (a b : (testLabels (phaseGenerators J)).carrier)
    (f g : YangMills.TestFunction) (x : (phaseFields J).domain) :
    (phaseFields J).field a f ((phaseFields J).field b g x) =
      (phaseFields J).field b g ((phaseFields J).field a f x) := by
  have comm : ∀ A ∈ Submodule.span ℂ (phaseGenerators J),
      ∀ B ∈ Submodule.span ℂ (phaseGenerators J), Commute (A f) (B g) := by
    intro A h
    induction h using Submodule.span_induction with
    | mem A ha =>
      intro B hb
      induction hb using Submodule.span_induction with
      | mem B hb =>
        obtain ⟨a,rfl⟩ := ha
        obtain ⟨b,rfl⟩ := hb
        show _ * _ = _ * _
        apply LinearMap.ext
        intro v
        exact Subtype.ext (Direct.field_commute J (Direct.sample ρ a f) (Direct.sample ρ b g) v.val)
      | zero => exact Commute.zero_right _
      | add _ _ _ _ h j => exact h.add_right j
      | smul c _ _ h => exact h.smul_right c
    | zero => exact fun _ _ => Commute.zero_left _
    | add _ _ _ _ h j => exact fun B hb => (h B hb).add_left (j B hb)
    | smul c _ _ h => exact fun B hb => (h B hb).smul_left c
  exact Subtype.ext (congrArg (fun v : Full C => v.val)
    (DFunLike.congr_fun (comm a.val a.property b.val b.property).eq (ambient hp _ x)))

theorem phase_domain (onto : Function.Surjective J.embed) :
    (phaseFields J).DomainAxioms where
  normalizedVacuum := vacuum_unit C hp
  denseDomain := by
    apply Direct.dense J ρ onto (Direct.lift_zero F)
    intro a f
    let label : (testLabels (phaseGenerators J)).carrier :=
      ⟨phaseTest J a,Submodule.subset_span (Set.mem_range_self a)⟩
    exact Submodule.subset_span ⟨[(label,f)],rfl⟩
  cyclicVacuum := word_cyclic hp _
  tempered A v := by
    let x := ambient hp (phaseGenerators J) v
    change Continuous (fun f => (A.val f x).val)
    have mem := A.property
    generalize A.val = B at *
    induction mem using Submodule.span_induction with
    | mem B hb =>
      obtain ⟨a,rfl⟩ := hb
      exact (Direct.fieldOn J x.val).continuous.comp (Direct.sample_continuous ρ a)
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h

variable (rep : Motion → (testLabels (phaseGenerators J)).carrier ≃ₗ[ℂ]
  (testLabels (phaseGenerators J)).carrier)

def phaseTheory :=
  withFields C hp (phaseFields J) (adjointLabels (phase_adjoint J)) rep

theorem phase_w3 : (phaseTheory J rep).W3 :=
  ⟨fun a b f g _ v => phase_exchange J a b f g v⟩

theorem phase_w1 (onto : Function.Surjective J.embed) : (phaseTheory J rep).W1 :=
  ⟨phase_domain J onto, word_adjoint hp (phase_adjoint J)⟩

theorem phase_w0 : (phaseTheory J rep).W0 :=
  w0 C hp _ _ _ rfl

end
end NativePisotInterface

#print axioms NativePisotInterface.phase_w3
#print axioms NativePisotInterface.phase_w1
#print axioms NativePisotInterface.phase_w0

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] (hp : 0 < massGap C)
    {labels : YangMills.FieldLabels} (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)

local notation "U" => translation (law C)
local notation "Ω" => fields.vacuum

/-- If arbitrary smeared fields commute, translation covariance and the
adjoint give reflected momentum laws for the two vacuum responses.
On the positive mass shells their common support is the origin. -/
theorem commuting_response
    (ha : fields.AdjointAxiom adj)
    (cov : (withFields C hp fields adj rep).W2)
    (all : ∀ a b f g (x : fields.domain),
      fields.field a f (fields.field b g x) = fields.field b g (fields.field a f x))
    (a : labels.carrier) (f : YangMills.TestFunction) :
    (fields.field a f Ω).val ∈ ℂ ∙ vacuum C hp := by
  let A := fields.field a f
  let B := fields.field (adj a) (YangMills.conjugateTest f)
  let act (t : Momentum) (x : fields.domain) : fields.domain :=
    ⟨action C hp (slide t) x.val,cov.domainInvariant (slide t) x.property⟩
  have act_eq (t : Momentum) (x : fields.domain) :
      (act t x).val = U t x.val := by
    change action C hp (slide t) _ = _
    rw [slide_action]
  have fixed (t : Momentum) : act t Ω = Ω :=
    Subtype.ext (cov.vacuumInvariant (slide t))
  have back (t : Momentum) (v : fields.domain) : act (-t) (act t v) = v := by
    apply Subtype.ext
    rw [act_eq,act_eq,← ContinuousLinearMap.comp_apply,translation_add,neg_add_cancel,translation_zero]
    rfl
  have star (x y : fields.domain) :
      ⟪(A x).val,y.val⟫_ℂ = ⟪x.val,(B y).val⟫_ℂ := ha a f x y
  apply reflected_spectrum hp (A Ω).val (B Ω).val
  intro t
  let D := fields.field (rep (slide (-t)) a) (testMove (slide (-t)) f)
  have transport (x : fields.domain) : act (-t) (A x) = D (act (-t) x) :=
    Subtype.ext (cov.fieldCovariance (slide (-t)) a f x)
  have left : act (-t) (A Ω) = D Ω := (transport Ω).trans (congrArg D (fixed _))
  have right : B (D Ω) = act (-t) (A (act t (B Ω))) := by
    rw [transport,back]
    exact all _ _ _ _ Ω
  have hv : U t (Ω).val = (Ω).val := (act_eq t Ω).symm.trans (congrArg Subtype.val (fixed _))
  rw [← act_eq,left,star,right,act_eq,← translated_inner,hv,← act_eq]
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg (starRingEnd ℂ) (star (act t (B Ω)) Ω)).trans (inner_conj_symm _ _))

/-- A globally commuting field algebra cannot supply a cyclic covariant
theory on this Hilbert space. This uses no assertion about merely
spacelike commutation. -/
theorem commuting_obstruction
    (same : (Ω).val = vacuum C hp) (h1 : (withFields C hp fields adj rep).W1)
    (all : ∀ a b f g (x : fields.domain),
      fields.field a f (fields.field b g x) = fields.field b g (fields.field a f x)) :
    ¬ (withFields C hp fields adj rep).W2 := by
  intro cov
  let K := ℂ ∙ vacuum C hp
  have acts := commuting_response hp fields adj rep h1.adjoint cov all
  have words (w : List (labels.carrier × YangMills.TestFunction)) :
      (fields.vector w).val ∈ K := by
    induction w with
    | nil => exact Submodule.mem_span_singleton.mpr ⟨1,(one_smul _ _).trans same.symm⟩
    | cons a w ih =>
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ih
      have eq : fields.vector w = c • Ω := Subtype.ext (hc.symm.trans (congrArg (c • ·) same.symm))
      rw [YangMills.FieldSystem.vector,eq,map_smul]
      exact K.smul_mem c (acts a.1 a.2)
  have le : fields.domain ≤ K := by
    rw [show fields.domain = _ from h1.domain.cyclicVacuum]
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact words w
  have dense : Dense (K : Set (Physical C)) := Dense.mono le h1.domain.denseDomain
  obtain ⟨w,li⟩ := independent_packets C hp
  have mem := K.closed_of_finiteDimensional.closure_subset (dense (w 0).val)
  have h := (K.mem_orthogonal _).mp (w 0).property _ mem
  exact li.ne_zero 0 (Subtype.ext (inner_self_eq_zero.mp h))

end
end NativePisotInterface
#print axioms NativePisotInterface.commuting_obstruction

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)

theorem phase_faithful (onto : Function.Surjective J.embed) : (phaseFields J).Faithful := by
  let S := phaseGenerators J
  let D := wordDomain hp S
  have dense : Dense (D : Set (Physical C)) := (phase_domain J onto).denseDomain
  intro label ne
  by_contra zero
  apply ne
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  have cont : Continuous fun v : Physical C => (label.val f ⟨v,Submodule.mem_top⟩).val := by
    have h := label.property
    generalize label.val = M at *
    induction h using Submodule.span_induction with
    | mem M h =>
      obtain ⟨a,rfl⟩ := h
      exact (Direct.field J (Direct.sample (Direct.lift F 0) a f)).continuous
    | zero => exact continuous_const
    | add _ _ _ _ h j => exact h.add j
    | smul c _ _ h => exact (continuous_const (y := c)).smul h
  have eq : (phaseFields J).field label f = 0 :=
    Classical.byContradiction fun h => zero ⟨f,h⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have cl := isClosed_eq cont (continuous_const (y := (0 : Physical C)))
  apply cl.closure_subset_iff.mpr _ (dense v.val)
  intro y h
  exact congrArg (fun w : D => w.val) (DFunLike.congr_fun eq ⟨y,h⟩)

theorem phase_not_w2 (onto : Function.Surjective J.embed)
    (rep : Motion → (testLabels (phaseGenerators J)).carrier ≃ₗ[ℂ]
      (testLabels (phaseGenerators J)).carrier) : ¬ (phaseTheory J rep).W2 :=
  commuting_obstruction hp (phaseFields J) (adjointLabels (phase_adjoint J)) rep
    rfl (phase_w1 J rep onto) (phase_exchange J)

/-- The public hierarchy must have a noncommuting pair outside the
spacelike relation on this spectrum. The input labels are arbitrary. -/
theorem required_response {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = vacuum C hp)
    (axioms : (withFields C hp fields adj rep).Axioms) :
    ∃ a b f g, ∃ v : fields.domain, ¬ YangMills.FieldSystem.SpacelikeSeparated f g ∧
      fields.field a f (fields.field b g v) ≠ fields.field b g (fields.field a f v) := by
  by_contra none
  apply commuting_obstruction hp fields adj rep same axioms.w1 _ axioms.w2
  intro a b f g v
  by_cases sep : YangMills.FieldSystem.SpacelikeSeparated f g
  · exact axioms.w3.locality a b f g sep v
  · exact Classical.byContradiction fun h => none ⟨a,b,f,g,v,sep,h⟩

/-- Same packet, positive threshold, Haar embedding and vacuum as in
adelic_packet. The W3 conclusion holds for every candidate label action.
Changing the label action cannot restore W2. -/
theorem direct_packet {τ : Subst 4} (hτ : τ.InvertiblePisot) :
    ∃ (β : ℝ) (ℓ : Fin 4 → ℝ) (hb : 1 ≤ β)
      (finite : {o : Overlap 4 | τ.RealOverlap β ℓ o}.Finite)
      (len : τ.LengthVec β ℓ) (p : IsPisotPoly τ.mat.charpoly β),
      letI := nodeFintype finite
      letI := Classical.decEq (Node τ β ℓ)
      let B := packet hb finite len
      let family := stationary hτ p len
      let ctx := canonicalCtx family
      ∃ (_ : Nonempty B.NC) (pos : 0 < massGap B)
        (K : JointVacuum B pos ctx.haar),
        Function.Surjective K.embed ∧
        (τ.mat.det.natAbs = 1 → ∀ x : Ambient τ.mat, ctx.project x = ctx.project (x.1,0)) ∧
        (∀ r : ℝ, 0 ≤ r → ((momentumMeasure B).projection
          {p : YangMills.Spacetime | p ∈ YangMills.forwardCone ∧
            p ≠ 0 ∧ YangMills.minkowskiSquare p < r^2} = 0 ↔ r ≤ massGap B)) ∧
        (phaseFields K).Faithful ∧
        ∀ rep : Motion → (testLabels (phaseGenerators K)).carrier ≃ₗ[ℂ]
          (testLabels (phaseGenerators K)).carrier,
          let T := phaseTheory K rep
          T.fields.vacuum.val = vacuum B pos ∧ T.W0 ∧ T.W1 ∧ T.W3 ∧ ¬ T.W2 := by
  obtain ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,_⟩ := adelic_packet hτ
  let := nodeFintype fin
  let := Classical.decEq (Node τ β ℓ)
  exact ⟨β,ℓ,hb,fin,len,p,ne,pos,K,onto,corner,sharp,phase_faithful K onto,
    fun rep => ⟨rfl,phase_w0 K rep,phase_w1 K rep onto,phase_w3 K rep,phase_not_w2 K onto rep⟩⟩

end
end NativePisotInterface

#print axioms NativePisotInterface.required_response
#print axioms NativePisotInterface.direct_packet

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical
noncomputable section
variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)

theorem phase_native (z : Ambient F.mat) (a : ContinuousMap (canonicalCtx F).GroupSpace ℂ)
    (f : YangMills.TestFunction) (v : Full C) :
    let s := (canonicalCtx F).project z
    Direct.shiftPhase J s (vacuum C hp) = vacuum C hp ∧
    Direct.shiftPhase J s (phaseTest J a f v).val =
      (phaseTest J (Direct.travel s a) f ⟨Direct.shiftPhase J s v.val,Submodule.mem_top⟩).val := by
  intro s
  exact ⟨Direct.shiftPhase_vacuum J s,
    Direct.native_covariance J (Direct.lift F 0) s a f v.val⟩

theorem direct_hierarchy_obstruction
    (onto : Function.Surjective J.embed)
    (rep : Motion → (testLabels (phaseGenerators J)).carrier ≃ₗ[ℂ]
      (testLabels (phaseGenerators J)).carrier)
    {g : YangMills.GaugeGroup} {w : YangMills.WilsonFamily g}
    (H : YangMills.Hierarchy w)
    (ident : HEq H.theory (phaseTheory J rep)) (sameH : H.H = hilbert C)
    (sameL : H.labels = testLabels (phaseGenerators J))
    (order : ℕ → ℕ) : ¬ H.Properties order := by
  intro h
  apply phase_not_w2 J onto rep
  have transfer : ∀ (space : YangMills.HilbertSpace) (labels : YangMills.FieldLabels)
      (theory : YangMills.WightmanTheory space labels), space = hilbert C →
      labels = testLabels (phaseGenerators J) →
      HEq theory (phaseTheory J rep) → theory.W2 → (phaseTheory J rep).W2 := by
    intro space labels theory e f'
    subst space
    subst labels
    intro same w2
    exact eq_of_heq same ▸ w2
  exact transfer _ _ H.theory sameH sameL ident h.reconstruction.axioms.w2

end
end NativePisotInterface
#print axioms NativePisotInterface.phase_native
#print axioms NativePisotInterface.direct_hierarchy_obstruction

namespace NativePisotInterface
open MeasureTheory Set Foundations.Substitutions.YangMills.Spectral
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PisotSpec.AdelicSadic SadicGeomContext
open scoped InnerProductSpace Classical Topology
noncomputable section

private theorem separated_regions :
    ∃ U V : Set Momentum, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ U, ∀ y ∈ V, square (x-y) < 0 := by
  let u : Momentum := EuclideanSpace.single 0 (1 : ℝ)
  have hz : energy u = 0 := by
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.last 3) = 0
    simp [Fin.last]
  have hn : space u ≠ 0 := by
    intro h
    have e := congrArg (fun z : Spatial => z 0) h
    change (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) (Fin.castSucc (0 : Fin 3)) = 0 at e
    simp at e
  have neg : square u < 0 := by
    rw [square,hz,zero_pow (by decide : (2:ℕ) ≠ 0),zero_sub]
    exact neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {p : Momentum × Momentum | square (p.1-p.2) < 0} :=
    isOpen_lt (cs.comp (continuous_fst.sub continuous_snd)) continuous_const
  obtain ⟨U,V,hu,x,hv,y,h⟩ := mem_nhds_prod_iff'.mp
    (op.mem_nhds (show (u,(0:Momentum)) ∈ _ from by change square (u-0) < 0; rwa [sub_zero]))
  exact ⟨U,V,hu,⟨u,x⟩,hv,⟨0,y⟩,fun _ hx _ hy => h (mk_mem_prod hx hy)⟩

theorem shifted_separation {U V : Set Momentum}
    (sep : ∀ x ∈ U, ∀ y ∈ V, square (x-y) < 0)
    {f g : YangMills.TestFunction} (hf : tsupport f ⊆ V) (t : Momentum)
    (hg : tsupport g ⊆ (fun x => x+t) ⁻¹' U) :
    YangMills.FieldSystem.SpacelikeSeparated g (testMove (slide (-t)) f) := by
  have inc : tsupport (testMove (slide (-t)) f) ⊆ (fun x => x+t) ⁻¹' tsupport f := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.add_const t))
    intro y h
    apply subset_tsupport
    change f (y+t) ≠ 0
    change testMove _ f y ≠ 0 at h
    rw [test_formula] at h
    change f (((1 : Frameˣ)⁻¹).val (y - -t)) ≠ 0 at h
    rwa [inv_one,sub_neg_eq_add] at h
  intro x hx y hy
  have e := sep (x+t) (hg hx) (y+t) (hf (inc hy))
  rw [add_sub_add_right_eq_sub] at e
  exact e

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    {C : CompletePacket L V ℝ} [Nonempty C.NC] {hp : 0 < massGap C}
    {F : Family 4} (J : JointVacuum C hp (canonicalCtx F).haar)
local notation "Obs" => ContinuousMap (GroupSpace (canonicalCtx F)) ℂ
local notation "ρ" => Direct.lift F 0
local notation "U" => translation (law C)
local notation "Ω" => vacuum C hp

/-- A W3 extension containing the original direct insertions must commute
with them on the vacuum even after moving one test independently. -/
theorem moved_commutes {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (cov : (withFields C hp fields adj rep).W2)
    (loc : fields.LocalCommutativity)
    (insert : ∀ a : Obs, ∃ l, ∀ f x, (fields.field l f x).val =
      Direct.field J (Direct.sample ρ a f) x.val)
    {R V' : Set Momentum} (op : IsOpen R) (ne : R.Nonempty)
    (sep : ∀ x ∈ R, ∀ y ∈ V', square (x-y) < 0)
    (a : Obs) (f : YangMills.TestFunction) (hf : tsupport f ⊆ V') (t : Momentum)
    (b : Obs) :
    let A := Direct.field J (Direct.sample ρ a f)
    let D := displaced A (-t)
    D (Direct.field J b Ω) = Direct.field J b (D Ω) := by
  intro A D
  obtain ⟨l,hl⟩ := insert a
  let B := fields.field (rep (slide (-t)) l) (testMove (slide (-t)) f)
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
  have image (v : fields.domain) : (B v).val = D v.val := by
    have e : act (-t) (fields.field l f (act t v)) = B (act (-t) (act t v)) :=
      Subtype.ext (cov.fieldCovariance (slide (-t)) l f (act t v))
    rw [back] at e
    rw [← e,act_eq,hl,act_eq]
    simp only [D,A,displaced,ContinuousLinearMap.comp_apply,neg_neg]
  obtain ⟨x,hx⟩ := ne
  have open' : IsOpen ((fun x => x+t) ⁻¹' R) := op.preimage (continuous_id.add_const t)
  refine Direct.commute_from_open J ρ D Ω open' ⟨x-t,by simpa only [mem_preimage,sub_add_cancel] using hx⟩ ?_ b
  intro c g hg
  obtain ⟨m,hm⟩ := insert c
  have e := congrArg (fun v : fields.domain => v.val)
    (loc m (rep (slide (-t)) l) g (testMove (slide (-t)) f)
      (shifted_separation sep hf t hg) fields.vacuum)
  change (fields.field m g (B fields.vacuum)).val = (B (fields.field m g fields.vacuum)).val at e
  rw [hm,image,image,hm,same] at e
  exact e.symm


/-- Every nonzero tick has a noncommuting response in the strict timelike
region from the origin. A tick transports the whole history. It is not
an operator localized at the origin. -/
theorem timelike_tick_response (i : Fin 4) :
    let z := (canonicalCtx F).project ((canonicalCtx F).tick i)
    ∃ (a : Obs) (f : YangMills.TestFunction), (∀ t ∈ tsupport f, 0 < square t) ∧
      Direct.shiftPhase J z (Direct.field J (Direct.sample ρ a f) Ω) ≠
        Direct.field J (Direct.sample ρ a f) (Direct.shiftPhase J z Ω) := by
  have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
  have op : IsOpen {t : Momentum | 0 < square t} := isOpen_lt continuous_const cs
  let t : Momentum := EuclideanSpace.single (Fin.last 3) (1:ℝ)
  have tm : energy t = 1 := by simp [energy,t]
  have sp : space t = 0 := by
    ext j
    fin_cases j <;> simp [space,t]
  have good : 0 < square t := by rw [square,tm,sp,norm_zero,one_pow,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]; exact one_pos
  obtain ⟨a,f,supp,h⟩ := Direct.tick_response F J i op ⟨t,good⟩
  exact ⟨a,f,fun _ ht => supp ht,h⟩

/-- Even adjoining new labels cannot restore covariance and locality
while retaining every original phase read on the invariant domain. -/
theorem no_local_extension {labels : YangMills.FieldLabels}
    (fields : YangMills.FieldSystem (hilbert C) labels)
    (adj : labels.carrier →ₛₗ[starRingEnd ℂ] labels.carrier)
    (rep : Motion → labels.carrier ≃ₗ[ℂ] labels.carrier)
    (same : fields.vacuum.val = Ω)
    (insert : ∀ a : Obs, ∃ l, ∀ f x, (fields.field l f x).val =
      Direct.field J (Direct.sample ρ a f) x.val) :
    ¬ ((withFields C hp fields adj rep).W2 ∧ fields.LocalCommutativity) := by
  rintro ⟨cov,loc⟩
  obtain ⟨R,V',op,ne,vo,vn,sep⟩ := separated_regions
  obtain ⟨a,f,supp,hit⟩ := Direct.tick_response F J 0 vo vn
  let b := Direct.sample ρ a f
  let A := Direct.field J b
  let B := Direct.field J (star b)
  have scalar : A Ω ∈ ℂ ∙ Ω := by
    apply reflected_spectrum hp (A Ω) (B Ω)
    intro t
    have eq : U (-t) (A (U t (B Ω))) = B (U (-t) (A Ω)) := by
      have e := moved_commutes J fields adj rep same cov loc insert op ne sep a f supp t (star b)
      simp only [displaced,ContinuousLinearMap.comp_apply,neg_neg,vacuum_fixed] at e
      exact e
    have h (x y : Physical C) : ⟪A x,y⟫_ℂ = ⟪x,B y⟫_ℂ := Direct.field_adjoint J b x y
    rw [h,← eq,← translated_inner (s := t),vacuum_fixed]
    have flip : ⟪Ω,A (U t (B Ω))⟫_ℂ = ⟪B Ω,U t (B Ω)⟫_ℂ :=
      (inner_conj_symm _ _).symm.trans
        ((congrArg (starRingEnd ℂ) (h (U t (B Ω)) Ω)).trans (inner_conj_symm _ _))
    exact flip
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp scalar
  let z := (canonicalCtx F).project ((canonicalCtx F).tick 0)
  apply hit
  change Direct.shiftPhase J z (A Ω) = A (Direct.shiftPhase J z Ω)
  rw [Direct.shiftPhase_vacuum,← eq,map_smul,Direct.shiftPhase_vacuum]

end
end NativePisotInterface

#print axioms NativePisotInterface.timelike_tick_response
#print axioms NativePisotInterface.no_local_extension
