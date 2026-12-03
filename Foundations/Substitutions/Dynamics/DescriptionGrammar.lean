import Foundations.Substitutions.Dynamics.SourceChoiceInventory

/-!
# The description grammar: a decision tree over partial image assignments

A source is a choice of image for every letter. The grammar never looks at classified sources: at a
node it holds a PARTIAL assignment `P` and uses only the child rules. Children of a state are known
exactly when both of its letters have images under `P` (`ChildP`).

* `Forces P`: a finite non-coincident set, closed under `ChildP`, made of assigned states, reachable by
  `ChildP` from an aligned seed `(a, b, 0)`, `a ≠ b`. (Forcing leaf.)
* `forces_sound`: if `P` forces, EVERY extension of `P` satisfies the census predicate `OwnedTrapU`
  with `designSeed`.
* `forces_of_counted`: if every state reachable under `P` from the seeds is assigned (no frontier),
  then any counted extension already makes `P` force. (A dead leaf contains no counted source.)
* `extends_branch`: an extension of `P` extends exactly the branch fixing its own image at the
  branching letter.

Hence the leaves of the tree (forcing / dead) partition the sources, the counted sources are exactly
the union of the forcing-leaf boxes, and the labelled count is the sum over forcing leaves of the
product of free choices; the owner of each source is its own matrix.
-/

namespace PisotSpec.DescriptionGrammar

open PisotSpec.SubstGraph PisotSpec.Subst PisotSpec.SourceChoiceCounting Classical

variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
variable (word : B → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ)

/-- A partial assignment of image choices. -/
abbrev Partial (n : ℕ) (B : Type*) := Fin n → Option B

def Extends (P : Partial n B) (x : Source (Fin n) B) : Prop := ∀ a b, P a = some b → x a = b

def Assigned (P : Partial n B) (o : Overlap n) : Prop := (P o.1).isSome ∧ (P o.2.1).isSome

/-- Children known from the partial assignment. -/
def ChildP (P : Partial n B) (o c : Overlap n) : Prop :=
  ∃ b₁ b₂, P o.1 = some b₁ ∧ P o.2.1 = some b₂ ∧ ChildW β ℓ o c (word b₁) (word b₂)

def AlignedSeed (s : Overlap n) : Prop := s.1 ≠ s.2.1 ∧ s.2.2 = 0

/-- A forcing leaf. -/
def Forces (P : Partial n B) : Prop :=
  ∃ T : Finset (Overlap n), (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o ∧ Assigned P o) ∧
    (∀ o ∈ T, ∀ c, ChildP word β ℓ P o c → c ∈ T) ∧
    ∃ v ∈ T, ∃ s, AlignedSeed s ∧ Relation.ReflTransGen (ChildP word β ℓ P) s v

variable {word β ℓ}

theorem childP_of_extends {P : Partial n B} {x : Source (Fin n) B} (hx : Extends P x) {o c : Overlap n}
    (h : ChildP word β ℓ P o c) : (substOf word x).IsChild β ℓ o c := by
  obtain ⟨b₁, b₂, h₁, h₂, hc⟩ := h
  rw [isChild_iff, hx _ _ h₁, hx _ _ h₂]
  exact hc

theorem childP_of_assigned {P : Partial n B} {x : Source (Fin n) B} (hx : Extends P x) {o c : Overlap n}
    (ho : Assigned P o) (h : (substOf word x).IsChild β ℓ o c) : ChildP word β ℓ P o c := by
  obtain ⟨h₁, h₂⟩ := ho
  obtain ⟨b₁, hb₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨b₂, hb₂⟩ := Option.isSome_iff_exists.mp h₂
  refine ⟨b₁, b₂, hb₁, hb₂, ?_⟩
  rw [isChild_iff, hx _ _ hb₁, hx _ _ hb₂] at h
  exact h

/-- **Soundness of forcing leaves.** -/
theorem forces_sound {P : Partial n B} (hP : Forces word β ℓ P) {x : Source (Fin n) B}
    (hx : Extends P x) : OwnedTrapU word β ℓ designSeed x := by
  obtain ⟨T, hT, hcl, v, hv, s, hs, hpath⟩ := hP
  refine ⟨T, fun o ho => ⟨(hT o ho).1, (hT o ho).2.1⟩, fun o ho c hc => ?_, v, hv, s, hs, ?_⟩
  · exact hcl o ho c (childP_of_assigned hx (hT o ho).2.2 hc)
  · clear hv
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (childP_of_extends hx hbc)

/-- **Dead leaves are empty.** If every state reachable under `P` from an aligned seed is assigned,
a counted extension makes `P` force. -/
theorem forces_of_counted {P : Partial n B}
    (hreach : ∀ s o, AlignedSeed s → Relation.ReflTransGen (ChildP word β ℓ P) s o → Assigned P o)
    {x : Source (Fin n) B} (hx : Extends P x) (h : OwnedTrapU word β ℓ designSeed x) :
    Forces word β ℓ P := by
  obtain ⟨T, hT, hcl, v, hv, s, hs, hpath⟩ := h
  have hs' : AlignedSeed s := hs
  have hp : Relation.ReflTransGen (ChildP word β ℓ P) s v := by
    clear hv
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (childP_of_assigned hx (hreach s _ hs' ih) hbc)
  refine ⟨T.filter fun o => Relation.ReflTransGen (ChildP word β ℓ P) s o, fun o ho => ?_,
    fun o ho c hc => ?_, v, Finset.mem_filter.mpr ⟨hv, hp⟩, s, hs', hp⟩
  · obtain ⟨hoT, hor⟩ := Finset.mem_filter.mp ho
    exact ⟨(hT o hoT).1, (hT o hoT).2, hreach s o hs' hor⟩
  · obtain ⟨hoT, hor⟩ := Finset.mem_filter.mp ho
    exact Finset.mem_filter.mpr ⟨hcl o hoT c (childP_of_extends hx hc), hor.tail hc⟩

/-- **Branching covers.** An extension of `P` extends the branch fixing its own image at `a`, and no
other branch at `a`. -/
theorem extends_branch {P : Partial n B} {x : Source (Fin n) B} (hx : Extends P x) (a : Fin n)
    (b : B) : Extends (Function.update P a (some b)) x ↔ x a = b := by
  constructor
  · intro h; exact h a b (by simp)
  · rintro rfl a' b' h'
    by_cases ha : a' = a
    · subst ha; simp at h'; exact h'
    · rw [Function.update_of_ne ha] at h'; exact hx a' b' h'

end PisotSpec.DescriptionGrammar
