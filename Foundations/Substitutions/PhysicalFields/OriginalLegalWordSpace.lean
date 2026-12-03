import Mathlib
import Foundations.Substitutions.Geometry.PhysicalWordRealization

/-! The ORIGINAL legal bi-infinite word space with its actual product
subspace topology. No given abstract minimal system, prescribed number
of letters, or special substitution presentation is used. -/
namespace OriginalLegalWordSpace
open Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A]

def block (u : ℤ → A) (i : ℤ) (n : ℕ) : List A :=
  (List.range n).map (fun j : ℕ => u (i+(j:ℤ)))

@[simp] theorem block_length (u : ℤ → A) (i : ℤ) (n : ℕ) : (block u i n).length=n := by
  simp [block]

theorem legalWord_infix (sigma : A → List A) {u v : List A}
    (hu : u.IsInfix v) (hv : LegalWord sigma v) : LegalWord sigma u := by
  obtain ⟨n,a,hv⟩ := hv
  exact ⟨n,a,hu.trans hv⟩

/-- Literal finite-coordinate slicing, used to retain actual source
factor witnesses rather than all paths in a legal-adjacency graph. -/
theorem block_slice (u : ℤ → A) (i : ℤ) (N k n : ℕ) (hk : k+n ≤ N) :
    ((block u i N).drop k).take n=block u (i+(k:ℤ)) n := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,block_length]
    omega
  · intro j hj₁ hj₂
    simp only [List.getElem_take,List.getElem_drop,block,List.getElem_map,List.getElem_range]
    congr 1
    push_cast
    omega

theorem block_infix (u : ℤ → A) (i : ℤ) (N k n : ℕ) (hk : k+n ≤ N) :
    (block u (i+(k:ℤ)) n).IsInfix (block u i N) := by
  rw [←block_slice u i N k n hk]
  exact (List.take_prefix n ((block u i N).drop k)).isInfix.trans
    (List.drop_suffix k (block u i N)).isInfix

def legalLabels (sigma : A → List A) : Set (ℤ → A) :=
  {u | ∀ i n, LegalWord sigma (block u i n)}

abbrev Space (sigma : A → List A) := {u : ℤ → A // u ∈ legalLabels sigma}

def toWord (sigma : A → List A) (u : Space sigma) : LegalBiInfiniteWord sigma := ⟨u.val,u.property⟩

def fromWord (sigma : A → List A) (u : LegalBiInfiniteWord sigma) : Space sigma := ⟨u.label,u.legal⟩

def actualWordEquiv (sigma : A → List A) : Space sigma ≃ LegalBiInfiniteWord sigma where
  toFun := toWord sigma
  invFun := fromWord sigma
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl

section Topology
variable [TopologicalSpace A] [DiscreteTopology A]

theorem block_continuous (i : ℤ) (n : ℕ) : Continuous (fun u : ℤ → A => block u i n) := by
  have hf : Continuous (fun u : ℤ → A => (fun j : Fin n => u (i+(j.val:ℤ)))) := by
    apply continuous_pi
    intro j
    exact continuous_apply _
  have hg : Continuous (List.ofFn : (Fin n → A) → List A) := continuous_of_discreteTopology
  have he : (fun u : ℤ → A => block u i n)=
      (fun u : ℤ → A => List.ofFn (fun j : Fin n => u (i+(j.val:ℤ)))) := by
    funext u
    apply List.ext_getElem <;> simp [block]
  rw [he]
  exact hg.comp hf

theorem legalLabels_closed (sigma : A → List A) : IsClosed (legalLabels sigma) := by
  have he : legalLabels sigma=⋂ (i : ℤ) (n : ℕ),
      (fun u : ℤ → A => block u i n) ⁻¹' {w | LegalWord sigma w} := by
    ext u
    simp [legalLabels]
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro n
  exact (isClosed_discrete _).preimage (block_continuous i n)

instance compactSpace (sigma : A → List A) : CompactSpace (Space sigma) :=
  isCompact_iff_compactSpace.mp (legalLabels_closed sigma).isCompact

def shift (sigma : A → List A) (k : ℤ) (u : Space sigma) : Space sigma :=
  ⟨(fun i => u.val (i+k)),by
    intro i n
    have h := u.property (i+k) n
    simpa [block,add_assoc,add_comm,add_left_comm] using h⟩

theorem shift_continuous (sigma : A → List A) (k : ℤ) : Continuous (shift sigma k) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (i+k)).comp continuous_subtype_val

instance shiftAction (sigma : A → List A) : AddAction ℤ (Space sigma) where
  vadd := shift sigma
  zero_vadd u := by
    change shift sigma 0 u=u
    apply Subtype.ext
    funext i
    change u.val (i+0)=u.val i
    simp
  add_vadd k l u := by
    change shift sigma (k+l) u=shift sigma k (shift sigma l u)
    apply Subtype.ext
    funext i
    change u.val (i+(k+l))=u.val ((i+k)+l)
    rw [add_assoc]

instance shiftContinuous (sigma : A → List A) : ContinuousConstVAdd ℤ (Space sigma) :=
  ⟨shift_continuous sigma⟩

def originLabel (sigma : A → List A) (u : Space sigma) : A := u.val 0

theorem originLabel_continuous (sigma : A → List A) : Continuous (originLabel sigma) :=
  (continuous_apply 0).comp continuous_subtype_val
end Topology

#print axioms legalWord_infix
#print axioms block_slice
#print axioms block_infix
#print axioms actualWordEquiv
#print axioms block_continuous
#print axioms legalLabels_closed
#print axioms compactSpace
#print axioms shift_continuous
#print axioms shiftAction
#print axioms originLabel_continuous
end OriginalLegalWordSpace
