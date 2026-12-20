import Foundations.Substitutions.Dynamics.SourceChoiceCounting
import Foundations.Substitutions.Dynamics.PisotTrapSpec

/-!
# The substitution overlap machine as a guarded exchange graph

Instantiates `SourceChoiceCounting` (Codex, 2026-11-16) for substitutions.

* controls: letters `Fin n`; choices: a finite type `B` of image words (`word : B → List (Fin n)`);
  a source assignment `x : Fin n → B` is the substitution `substOf word x`.
* vertices: a finite carrier `C` of overlaps, for a fixed length vector `ℓ` and inflation `β`.
* edge `u → v`: `v` is a child of `u`. It depends on the source only through the images of the two
  letters of `u`; when they are the same letter the two uses share one control.
* forbidden: `u` is coincident or not an overlap, or some child of `u` is coincident or leaves `C`.
  Exits from the carrier are losing, never dropped.

`hasOwnedTrap_iff`: the generic `HasOwnedTrap` on this graph is exactly a non-coincident, child-closed
overlap set inside `C` with a state reachable from a seed, for the chosen substitution.
`owned_count`: hence the number of such sources is the explicit signed product sum.

Not proved here: that a given carrier contains every relevant child (the a priori offset bound), and
the seed policy (design seeds or real overlaps) — both stay explicit parameters.
-/

namespace PisotSpec.SubstGraph

open PisotSpec.SourceChoiceCounting PisotSpec.Subst Classical

noncomputable section

variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-- The substitution chosen by a source assignment. -/
def substOf (word : B → List (Fin n)) (x : Source (Fin n) B) : Subst n := ⟨fun a => word (x a)⟩

/-- The child relation for explicit image words `w₁` (first sheet) and `w₂` (second sheet). -/
def ChildW (β : ℝ) (ℓ : Fin n → ℝ) (o c : Overlap n) (w₁ w₂ : List (Fin n)) : Prop :=
  ∃ j k : ℕ, ∃ hj : j < w₁.length, ∃ hk : k < w₂.length,
    c = (w₁[j], w₂[k], β * o.2.2 + pos ℓ w₂ k - pos ℓ w₁ j) ∧ IsOverlap ℓ c

theorem isChild_iff (word : B → List (Fin n)) (x : Source (Fin n) B) (β : ℝ) (ℓ : Fin n → ℝ)
    (o c : Overlap n) :
    (substOf word x).IsChild β ℓ o c ↔ ChildW β ℓ o c (word (x o.1)) (word (x o.2.1)) := Iff.rfl

/-- A condition on the pair of choices at two controls (which may coincide), as an expression. -/
def pairExpr (a₁ a₂ : Fin n) (P : B → B → Prop) : Expr (Fin n) B :=
  anyExpr (((Finset.univ : Finset (B × B)).filter fun q => P q.1 q.2).toList.map
    fun q => Expr.andE (chooseAt a₁ {q.1}) (chooseAt a₂ {q.2}))

theorem eval_pairExpr (a₁ a₂ : Fin n) (P : B → B → Prop) (x : Source (Fin n) B) :
    eval (pairExpr a₁ a₂ P) x = true ↔ P (x a₁) (x a₂) := by
  rw [pairExpr, eval_anyExpr]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have hP := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    have h2 : (eval (chooseAt a₁ {q.1}) x && eval (chooseAt a₂ {q.2}) x) = true := hx
    rw [Bool.and_eq_true, eval_chooseAt, eval_chooseAt, Finset.mem_singleton,
      Finset.mem_singleton] at h2
    rw [h2.1, h2.2]
    exact hP
  · intro h
    refine ⟨_, List.mem_map.mpr ⟨(x a₁, x a₂), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), rfl⟩, ?_⟩
    show (eval (chooseAt a₁ {x a₁}) x && eval (chooseAt a₂ {x a₂}) x) = true
    rw [Bool.and_eq_true, eval_chooseAt, eval_chooseAt]
    exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

variable (word : B → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ) (C : Finset (Overlap n))

/-- Guarded edge: `v` is a child of `u` under the chosen images of the two letters of `u`. -/
def edge (u v : C) : Expr (Fin n) B :=
  pairExpr u.1.1 u.1.2.1 fun b₁ b₂ => ChildW β ℓ u.1 v.1 (word b₁) (word b₂)

theorem eval_edge (x : Source (Fin n) B) (u v : C) :
    eval (edge word β ℓ C u v) x = true ↔ (substOf word x).IsChild β ℓ u.1 v.1 := by
  rw [edge, eval_pairExpr]
  exact (isChild_iff word x β ℓ u.1 v.1).symm

/-- Forbidden flag: `u` is coincident or not an overlap, or some child of `u` is coincident or
leaves the carrier. -/
def bad (u : C) : Expr (Fin n) B :=
  if coincident u.1 ∨ ¬ IsOverlap ℓ u.1 then Expr.one
  else pairExpr u.1.1 u.1.2.1 fun b₁ b₂ =>
    ∃ c, ChildW β ℓ u.1 c (word b₁) (word b₂) ∧ (coincident c ∨ c ∉ C)

theorem eval_bad (x : Source (Fin n) B) (u : C) :
    eval (bad word β ℓ C u) x = true ↔
      (coincident u.1 ∨ ¬ IsOverlap ℓ u.1) ∨
        ∃ c, (substOf word x).IsChild β ℓ u.1 c ∧ (coincident c ∨ c ∉ C) := by
  unfold bad
  by_cases h : coincident u.1 ∨ ¬ IsOverlap ℓ u.1
  · rw [if_pos h]
    exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · rw [if_neg h, eval_pairExpr]
    constructor
    · intro hc
      exact Or.inr hc
    · rintro (h' | hc)
      · exact absurd h' h
      · exact hc

/-- A source-owned substitution obstruction inside the carrier: a non-coincident, child-closed set of
overlaps with a state reachable from a seed, all under the one chosen substitution. -/
def OwnedTrapIn (seeds : C → Expr (Fin n) B) (x : Source (Fin n) B) : Prop :=
  ∃ T : Finset (Overlap n), T ⊆ C ∧
    (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) ∧
    (∀ o ∈ T, ∀ c, (substOf word x).IsChild β ℓ o c → c ∈ T) ∧
    ∃ v : C, v.1 ∈ T ∧ ∃ s : C, eval (seeds s) x = true ∧
      Relation.ReflTransGen (fun a b : C => (substOf word x).IsChild β ℓ a.1 b.1) s v

/-- **Translation.** The generic owned-trap predicate on the substitution graph is exactly a
source-owned substitution obstruction inside the carrier. -/
theorem hasOwnedTrap_iff (seeds : C → Expr (Fin n) B) (x : Source (Fin n) B) :
    HasOwnedTrap (edge word β ℓ C) (bad word β ℓ C) seeds x ↔ OwnedTrapIn word β ℓ C seeds x := by
  have hedge : ∀ a b : C, edgeAt (edge word β ℓ C) x a b ↔
      (substOf word x).IsChild β ℓ a.1 b.1 := fun a b => eval_edge word β ℓ C x a b
  have hrel : ∀ s v : C, Relation.ReflTransGen (edgeAt (edge word β ℓ C) x) s v ↔
      Relation.ReflTransGen (fun a b : C => (substOf word x).IsChild β ℓ a.1 b.1) s v := by
    intro s v
    constructor <;> intro h
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact ih.tail ((hedge _ _).mp hab)
    · induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hab ih => exact ih.tail ((hedge _ _).mpr hab)
  constructor
  · rintro ⟨T', ⟨havoid, hclosed⟩, v, hv, s, hs, hpath⟩
    have hbad : ∀ u ∈ T', ¬ ((coincident u.1 ∨ ¬ IsOverlap ℓ u.1) ∨
        ∃ c, (substOf word x).IsChild β ℓ u.1 c ∧ (coincident c ∨ c ∉ C)) := by
      intro u hu hb
      exact havoid u hu ((mem_verticesAt _ _ _).mpr ((eval_bad word β ℓ C x u).mpr hb))
    refine ⟨T'.image Subtype.val, ?_, ?_, ?_, v, Finset.mem_image_of_mem _ hv, s,
      (mem_verticesAt _ _ _).mp hs, (hrel s v).mp hpath⟩
    · intro o ho
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ho
      exact u.2
    · intro o ho
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ho
      have hb := hbad u hu
      exact ⟨not_not.mp fun h => hb (Or.inl (Or.inr h)), fun h => hb (Or.inl (Or.inl h))⟩
    · intro o ho c hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ho
      have hb := hbad u hu
      have hcC : c ∈ C := not_not.mp fun hnot => hb (Or.inr ⟨c, hc, Or.inr hnot⟩)
      have hmem : (⟨c, hcC⟩ : C) ∈ T' := hclosed u hu ⟨c, hcC⟩ ((hedge u ⟨c, hcC⟩).mpr hc)
      exact Finset.mem_image.mpr ⟨⟨c, hcC⟩, hmem, rfl⟩
  · rintro ⟨T, hTC, hTo, hT, v, hv, s, hs, hpath⟩
    refine ⟨C.attach.filter (fun u => u.1 ∈ T), ⟨?_, ?_⟩, v,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hv⟩, s, (mem_verticesAt _ _ _).mpr hs,
      (hrel s v).mpr hpath⟩
    · intro u hu hb
      have huT := (Finset.mem_filter.mp hu).2
      rcases (eval_bad word β ℓ C x u).mp ((mem_verticesAt _ _ _).mp hb) with
        (hc | hno) | ⟨c, hc, hcc | hcC⟩
      · exact (hTo _ huT).2 hc
      · exact hno (hTo _ huT).1
      · exact (hTo _ (hT _ huT c hc)).2 hcc
      · exact hcC (hTC (hT _ huT c hc))
    · intro u hu w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
        hT _ (Finset.mem_filter.mp hu).2 _ ((hedge u w).mp hw)⟩

/-- **Exact count of sources owning a substitution obstruction in the carrier**, as the explicit
signed sum of products of local image-choice counts. No per-source trap verdict is an input. -/
theorem owned_count (seeds : C → Expr (Fin n) B) :
    ((Finset.univ.filter fun x : Source (Fin n) B => OwnedTrapIn word β ℓ C seeds x).card : ℤ) =
      mass (expand (ownedExpr (edge word β ℓ C) (bad word β ℓ C) seeds)) := by
  have h := owned_count_formula (edge word β ℓ C) (bad word β ℓ C) seeds
  have heq : (Finset.univ.filter fun x : Source (Fin n) B => OwnedTrapIn word β ℓ C seeds x) =
      Finset.univ.filter fun x : Source (Fin n) B =>
        HasOwnedTrap (edge word β ℓ C) (bad word β ℓ C) seeds x :=
    Finset.filter_congr fun x _ => (hasOwnedTrap_iff word β ℓ C seeds x).symm
  rw [heq]
  exact h

/-- **Per-owner count `T(M)`.** For an owner box (for a matrix `M`: the images with `M`'s row counts),
the number of its sources owning a substitution obstruction in the carrier is the explicit signed sum
of products of local choice counts, each intersected with the owner's row-local choices. -/
theorem owner_trapped_count (seeds : C → Expr (Fin n) B) (owner : Box (Fin n) B) :
    ((Finset.univ.filter fun x : Source (Fin n) B =>
        OwnedTrapIn word β ℓ C seeds x ∧ x ∈ points owner).card : ℤ) =
      ((expand (ownedExpr (edge word β ℓ C) (bad word β ℓ C) seeds)).map
        fun t => t.1 * ∏ a, ((t.2 a ∩ owner a).card : ℤ)).sum := by
  have heq : (Finset.univ.filter fun x : Source (Fin n) B =>
        OwnedTrapIn word β ℓ C seeds x ∧ x ∈ points owner) =
      Finset.univ.filter fun x : Source (Fin n) B =>
        eval (Expr.andE (ownedExpr (edge word β ℓ C) (bad word β ℓ C) seeds) (Expr.atom owner)) x
          = true := by
    apply Finset.filter_congr
    intro x _
    change _ ↔ (eval (ownedExpr (edge word β ℓ C) (bad word β ℓ C) seeds) x &&
      eval (Expr.atom owner) x) = true
    rw [Bool.and_eq_true, eval_ownedExpr, hasOwnedTrap_iff]
    simp [eval]
  rw [heq, ← countExpr_eq_card, restricted_count_formula]

/-! ## Carrier completeness (existence form) and explicit seed policies -/

/-- Any source predicate as an expression (a disjunction of singleton boxes). -/
def ofPred (P : Source (Fin n) B → Prop) : Expr (Fin n) B :=
  anyExpr (((Finset.univ : Finset (Source (Fin n) B)).filter P).toList.map
    fun y => Expr.atom (fun a => {y a}))

theorem eval_ofPred (P : Source (Fin n) B → Prop) (x : Source (Fin n) B) :
    eval (ofPred P) x = true ↔ P x := by
  rw [ofPred, eval_anyExpr]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    have hP := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    simp only [eval, decide_eq_true_eq, points, Fintype.mem_piFinset, Finset.mem_singleton] at hx
    rw [funext hx]
    exact hP
  · intro h
    refine ⟨_, List.mem_map.mpr ⟨x, Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), rfl⟩, ?_⟩
    simp [eval, points]

/-- A finite path lies in a finite set, and stays a path in every larger carrier. -/
theorem path_in_finset {α : Type*} (r : α → α → Prop) {s v : α}
    (h : Relation.ReflTransGen r s v) :
    ∃ P : Finset α, s ∈ P ∧ v ∈ P ∧ ∀ C' : Finset α, P ⊆ C' → ∀ (hs : s ∈ C') (hv : v ∈ C'),
      Relation.ReflTransGen (fun a b : C' => r a.1 b.1) ⟨s, hs⟩ ⟨v, hv⟩ := by
  induction h with
  | refl =>
    exact ⟨{s}, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      fun C' _ hs hv => Relation.ReflTransGen.refl⟩
  | tail _ hbc ih =>
    obtain ⟨P, hsP, hbP, hP⟩ := ih
    refine ⟨insert _ P, Finset.mem_insert_of_mem hsP, Finset.mem_insert_self _ _,
      fun C' hC hs hv => ?_⟩
    have hPC : P ⊆ C' := fun a ha => hC (Finset.mem_insert_of_mem ha)
    exact (hP C' hPC hs (hPC hbP)).tail hbc

/-- Seed expressions on a carrier from a seed policy on all overlaps (design seeds, real overlaps, …). -/
def seedsOf (seedProp : Overlap n → Source (Fin n) B → Prop) : C → Expr (Fin n) B :=
  fun s => ofPred (seedProp s.1)

/-- A source-owned obstruction with NO carrier bound: any finite non-coincident child-closed overlap
set with a state reachable from a seed. -/
def OwnedTrapU (seedProp : Overlap n → Source (Fin n) B → Prop) (x : Source (Fin n) B) : Prop :=
  ∃ T : Finset (Overlap n), (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) ∧
    (∀ o ∈ T, ∀ c, (substOf word x).IsChild β ℓ o c → c ∈ T) ∧
    ∃ v ∈ T, ∃ s, seedProp s x ∧ Relation.ReflTransGen ((substOf word x).IsChild β ℓ) s v

theorem ownedTrapU_of_in (seedProp : Overlap n → Source (Fin n) B → Prop) (x : Source (Fin n) B)
    (h : OwnedTrapIn word β ℓ C (seedsOf C seedProp) x) : OwnedTrapU word β ℓ seedProp x := by
  have key : ∀ a b : C, Relation.ReflTransGen
      (fun a b : C => (substOf word x).IsChild β ℓ a.1 b.1) a b →
      Relation.ReflTransGen ((substOf word x).IsChild β ℓ) a.1 b.1 := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail hstep
  obtain ⟨T, -, hTo, hT, v, hv, s, hs, hpath⟩ := h
  exact ⟨T, hTo, hT, v.1, hv, s.1, (eval_ofPred _ x).mp hs, key s v hpath⟩

theorem exists_carrier_of_U (seedProp : Overlap n → Source (Fin n) B → Prop)
    (x : Source (Fin n) B) (h : OwnedTrapU word β ℓ seedProp x) :
    ∃ D : Finset (Overlap n), ∀ C' : Finset (Overlap n), D ⊆ C' →
      OwnedTrapIn word β ℓ C' (seedsOf C' seedProp) x := by
  obtain ⟨T, hTo, hT, v, hv, s, hs, hpath⟩ := h
  obtain ⟨P, hsP, -, hP⟩ := path_in_finset _ hpath
  refine ⟨T ∪ P, fun C' hC => ?_⟩
  have hTC : T ⊆ C' := fun a ha => hC (Finset.mem_union_left _ ha)
  have hPC : P ⊆ C' := fun a ha => hC (Finset.mem_union_right _ ha)
  exact ⟨T, hTC, hTo, hT, ⟨v, hTC hv⟩, hv, ⟨s, hPC hsP⟩, (eval_ofPred _ x).mpr hs,
    hP C' hPC (hPC hsP) (hTC hv)⟩

/-- **Carrier completeness.** There is a finite carrier beyond which the bounded machine decides the
unbounded obstruction predicate for every source: no trap is missed by truncation. -/
theorem exists_complete_carrier (seedProp : Overlap n → Source (Fin n) B → Prop) :
    ∃ C₀ : Finset (Overlap n), ∀ C' : Finset (Overlap n), C₀ ⊆ C' → ∀ x : Source (Fin n) B,
      OwnedTrapIn word β ℓ C' (seedsOf C' seedProp) x ↔ OwnedTrapU word β ℓ seedProp x := by
  refine ⟨Finset.univ.biUnion fun x : Source (Fin n) B =>
    if h : OwnedTrapU word β ℓ seedProp x then
      Classical.choose (exists_carrier_of_U word β ℓ seedProp x h) else ∅, ?_⟩
  intro C' hC x
  refine ⟨ownedTrapU_of_in word β ℓ C' seedProp x, fun h => ?_⟩
  apply Classical.choose_spec (exists_carrier_of_U word β ℓ seedProp x h) C'
  intro o ho
  apply hC
  refine Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, ?_⟩
  rw [dif_pos h]
  exact ho

/-- **Exact count for the unbounded machine.** For every sufficiently large finite carrier, the number
of sources owning an obstruction (no carrier bound) is the explicit signed product sum. -/
theorem owned_count_unbounded (seedProp : Overlap n → Source (Fin n) B → Prop) :
    ∃ C₀ : Finset (Overlap n), ∀ C' : Finset (Overlap n), C₀ ⊆ C' →
      ((Finset.univ.filter fun x : Source (Fin n) B => OwnedTrapU word β ℓ seedProp x).card : ℤ) =
        mass (expand (ownedExpr (edge word β ℓ C') (bad word β ℓ C') (seedsOf C' seedProp))) := by
  obtain ⟨C₀, h⟩ := exists_complete_carrier word β ℓ seedProp
  refine ⟨C₀, fun C' hC => ?_⟩
  have heq := Finset.filter_congr (s := (Finset.univ : Finset (Source (Fin n) B)))
    (fun x _ => (h C' hC x).symm)
  rw [heq]
  exact owned_count word β ℓ C' (seedsOf C' seedProp)

end

end PisotSpec.SubstGraph
