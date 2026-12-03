import Foundations.Substitutions.Model.SourceMassBudget
import Foundations.Substitutions.Dynamics.NativeIntervalCharge
import Foundations.Substitutions.Dynamics.OverlapLength
import Foundations.Substitutions.Dynamics.AlgebraicOverlapCarrier

/-! Build the mass budget from an original substitution on a finite complete
carrier. The seed predicate remains explicit and every child is indexed by
the two occurrences in the original images. -/

namespace PisotSpec.SourceMassBudget.Native
open Foundations.Substitutions.Model PairedOccurrenceEnumeration
open Classical
noncomputable section
variable {n : ℕ}

def place (o : Subst.Overlap n) : PairState (Fin n) ℝ := ⟨o.1,o.2.1,0,o.2.2⟩
def readState (q : PairState (Fin n) ℝ) : Subst.Overlap n :=
  (q.plusLabel,q.minusLabel,separation q)

@[simp] theorem read_place (o : Subst.Overlap n) : readState (place o) = o := by
  rcases o with ⟨a,b,u⟩
  simp [place,readState,separation]

theorem overlap_iff (σ : Subst n) (β : ℝ) (ell : Fin n → ℝ) (q : PairState (Fin n) ℝ) :
    InteriorOverlap (nativeGeometry σ β ell) q ↔ Subst.IsOverlap ell (readState q) := by
  simp only [InteriorOverlap,nativeGeometry,Subst.IsOverlap,readState,separation]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem member_child (σ : Subst n) (β : ℝ) (ell : Fin n → ℝ) (o : Subst.Overlap n)
    {jk : ℕ × ℕ} {q : PairState (Fin n) ℝ}
    (member : (jk,q) ∈ overlappingChildren (nativeGeometry σ β ell) (place o)) :
    readState q = σ.childAt β ell o jk.1 jk.2 ∧ σ.IsChild β ell o (readState q) := by
  obtain ⟨legal,ov⟩ := every_enumerated_child_is_legal _ _ _ _ _ member
  obtain ⟨hj,ha⟩ := List.getElem?_eq_some_iff.mp legal.1
  obtain ⟨hk,hb⟩ := List.getElem?_eq_some_iff.mp legal.2.1
  change jk.1 < (σ.img o.1).length at hj
  change jk.2 < (σ.img o.2.1).length at hk
  change (σ.img o.1)[jk.1] = q.plusLabel at ha
  change (σ.img o.2.1)[jk.2] = q.minusLabel at hb
  have off := legal_child_separation _ _ _ _ _ legal
  simp only [nativeGeometry,place,separation,sub_zero,prefixOffset_eq_pos] at off
  have pos : separation q = β * o.2.2 + Subst.pos ell (σ.img o.2.1) jk.2 -
      Subst.pos ell (σ.img o.1) jk.1 := by unfold separation; linarith
  have eqn : readState q = ((σ.img o.1)[jk.1],(σ.img o.2.1)[jk.2],
      β * o.2.2 + Subst.pos ell (σ.img o.2.1) jk.2 - Subst.pos ell (σ.img o.1) jk.1) := by
    simp only [readState,ha,hb,pos]
  exact ⟨by simpa only [Subst.childAt,List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hk] using eqn,
    ⟨jk.1,jk.2,hj,hk,eqn,(overlap_iff σ β ell q).mp ov⟩⟩

theorem child_member (σ : Subst n) (β : ℝ) (ell : Fin n → ℝ) {o t : Subst.Overlap n}
    (child : σ.IsChild β ell o t) :
    ∃ e ∈ overlappingChildren (nativeGeometry σ β ell) (place o), readState e.2 = t := by
  obtain ⟨j,k,hj,hk,rfl,overlap⟩ := child
  let q : PairState (Fin n) ℝ := ⟨(σ.img o.1)[j], (σ.img o.2.1)[k],
      Subst.pos ell (σ.img o.1) j, β * o.2.2 + Subst.pos ell (σ.img o.2.1) k⟩
  refine ⟨((j,k),q),every_legal_child_is_enumerated _ _ _ _ _ ?_ ((overlap_iff σ β ell q).mpr overlap),rfl⟩
  refine ⟨List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,?_,?_⟩ <;>
    simp [q,place,nativeGeometry,prefixOffset_eq_pos]

variable (σ : Subst n) (β : ℝ) (ell : Fin n → ℝ) (hβ : 1 < β) (lengths : σ.LengthVec β ell)
    (D : Finset (Subst.Overlap n))

def proper := D.filter (Subst.IsOverlap ell)

private def target (s : proper ell D) (jk : ℕ × ℕ) : proper ell D :=
  let c := σ.childAt β ell s.val jk.1 jk.2
  if mem : c ∈ proper ell D then ⟨c,mem⟩ else s

variable (closed : ∀ o ∈ D, ∀ t, σ.IsChild β ell o t → t ∈ D)

include closed in
private theorem target_member (s : proper ell D) {jk : ℕ × ℕ} {q : PairState (Fin n) ℝ}
    (member : (jk,q) ∈ overlappingChildren (nativeGeometry σ β ell) (place s.val)) :
    (target σ β ell D s jk).val = readState q := by
  obtain ⟨same,child⟩ := member_child σ β ell s.val member
  have mem : readState q ∈ proper ell D := Finset.mem_filter.mpr ⟨
    closed _ (Finset.mem_filter.mp s.property).1 _ child,
    (overlap_iff σ β ell q).mp ((every_enumerated_child_is_legal _ _ _ _ _ member).2)⟩
  simp [target,← same,mem]

def packet : CompletePacket (Fin n) (proper ell D) ℝ where
  system := nativeGeometry σ β ell
  beta_gt_one := hβ
  length_positive := lengths.1
  substitution_length := native_geometry_lengths σ β ell lengths
  state := fun s => place s.val
  state_injective := by
    intro s t eqn
    exact Subtype.ext (by simpa using congrArg readState eqn)
  normalised := by intro i; simp [place,normalise,separation]
  overlap i := (overlap_iff σ β ell _).mpr (by simpa using (Finset.mem_filter.mp i.property).2)
  target := target σ β ell D
  child_normalises := by
    rintro i ⟨jk,q⟩ he
    have same := target_member σ β ell D closed i he
    exact (congrArg place same).symm

theorem packet_step (s t : proper ell D) :
    Packet.step (packet σ β ell hβ lengths D closed) s t ↔ σ.IsChild β ell s.val t.val := by
  constructor
  · rintro ⟨⟨jk,q⟩,he,eqn⟩
    have same : t.val = readState q :=
      (congrArg Subtype.val eqn).symm.trans (target_member σ β ell D closed s he)
    exact same ▸ (member_child σ β ell _ he).2
  · intro hc
    obtain ⟨⟨jk,q⟩,he,same⟩ := child_member σ β ell hc
    exact ⟨(jk,q),he,Subtype.ext ((target_member σ β ell D closed s he).trans same)⟩

def seedSet (seed : Subst.Overlap n → Prop) : Finset (proper ell D) :=
  Finset.univ.filter (fun s => seed s.val)

theorem packet_coin (s : proper ell D) :
    (packet σ β ell hβ lengths D closed).coincidence s = false ↔ ¬ Subst.coincident s.val := by
  simp [packet,CompletePacket.coincidence,place,separation,Subst.coincident]

/-- Literal return witnesses or census seeds can be used here. For the
reverse implication the selected carrier must contain all declared seeds. -/
theorem packet_owns_iff (seed : Subst.Overlap n → Prop)
    (covered : ∀ s, seed s → s ∈ proper ell D) :
    Packet.owns (packet σ β ell hβ lengths D closed) (seedSet ell D seed) ↔
      ∃ T : Finset (Subst.Overlap n), (∀ t ∈ T, Subst.IsOverlap ell t ∧ ¬ Subst.coincident t) ∧
        (∀ s ∈ T, ∀ t, σ.IsChild β ell s t → t ∈ T) ∧
        ∃ v ∈ T, ∃ s, seed s ∧ Relation.ReflTransGen (σ.IsChild β ell) s v := by
  let P := packet σ β ell hβ lengths D closed
  have pos (s : proper ell D) : Subst.IsOverlap ell s.val := (Finset.mem_filter.mp s.property).2
  have land {s t} (hs : s ∈ proper ell D) (hc : σ.IsChild β ell s t) : t ∈ proper ell D := by
    have ht := closed _ (Finset.mem_filter.mp hs).1 _ hc
    obtain ⟨_,_,_,_,_,hov⟩ := hc
    exact Finset.mem_filter.mpr ⟨ht,hov⟩
  have lift {s v} (path : Relation.ReflTransGen (σ.IsChild β ell) s v) (hs : s ∈ proper ell D) :
      ∃ hv : v ∈ proper ell D, Relation.ReflTransGen (Packet.step P) ⟨s,hs⟩ ⟨v,hv⟩ := by
    induction path with
    | refl => exact ⟨hs,.refl⟩
    | tail _ e ih =>
      obtain ⟨hw,path⟩ := ih
      exact ⟨land hw e,path.tail ((packet_step σ β ell hβ lengths D closed _ _).mpr e)⟩
  constructor
  · rintro ⟨U,nc,cl,v,hv,reach⟩
    obtain ⟨s,hs,path⟩ := (SourceChoiceCounting.reachable_iff _ _ _).mp reach
    refine ⟨U.image Subtype.val,?_,?_,v.val,Finset.mem_image_of_mem _ hv,s.val,
      (Finset.mem_filter.mp hs).2,?_⟩
    · intro t ht
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨pos w,(packet_coin σ β ell hβ lengths D closed w).mp (nc w hw)⟩
    · intro t ht z e
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
      let u : proper ell D := ⟨z,land w.property e⟩
      exact Finset.mem_image_of_mem Subtype.val
        (cl w hw u ((packet_step σ β ell hβ lengths D closed w u).mpr e))
    · exact Relation.ReflTransGen.lift Subtype.val (fun _ _ e =>
        (packet_step σ β ell hβ lengths D closed _ _).mp e) s v path
  · rintro ⟨T,ok,cl,v,hv,s,hs,path⟩
    obtain ⟨hvD,hp⟩ := lift path (covered s hs)
    let u : proper ell D := ⟨v,hvD⟩
    let U := Finset.univ.filter (fun w : proper ell D => w.val ∈ T)
    refine ⟨U,?_,?_,u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,?_⟩
    · intro w hw
      exact (packet_coin σ β ell hβ lengths D closed w).mpr (ok _ (Finset.mem_filter.mp hw).2).2
    · intro w hw z e
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,cl _ (Finset.mem_filter.mp hw).2 _
        ((packet_step σ β ell hβ lengths D closed w z).mp e)⟩
    · exact (SourceChoiceCounting.reachable_iff _ _ _).mpr
        ⟨⟨s,covered s hs⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,hp⟩

theorem original_source_budget {B : Type*} [Fintype B] [DecidableEq B]
    (word : B → List (Fin n)) (x : SourceChoiceCounting.Source (Fin n) B)
    (beta : ℝ) (one_lt : 1 < beta) (length : Fin n → ℝ)
    (natural : (SubstGraph.substOf word x).LengthVec beta length)
    (carrier : Finset (Subst.Overlap n))
    (complete : ∀ o ∈ carrier, ∀ t, (SubstGraph.substOf word x).IsChild beta length o t → t ∈ carrier)
    (seed : Subst.Overlap n → SourceChoiceCounting.Source (Fin n) B → Prop)
    (admitted : ∀ s, seed s x → s ∈ proper length carrier) :
    Foundations.Substitutions.Model.HasClosedClass
      (Packet.kernel (packet (SubstGraph.substOf word x) beta length one_lt natural carrier complete)
        (seedSet length carrier (fun s => seed s x))) () ↔
        SubstGraph.OwnedTrapU word beta length seed x :=
  (Packet.kernel_closed_iff_owns _ _).trans (packet_owns_iff _ _ _ _ _ _ _ _ admitted)

end
end PisotSpec.SourceMassBudget.Native
