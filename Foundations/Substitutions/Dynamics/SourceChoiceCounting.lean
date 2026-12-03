import Mathlib
import Foundations.Substitutions.Dynamics.FiniteTrapCore

/-!
Exact source-choice counting from a finite guarded exchange graph.
One choice is made per source control and is shared by EVERY use of that
control. Boolean reachability expressions compile to signed sums of boxes;
their counts are sums of products of local choice-set cardinalities.
No characteristic polynomial, reducibility predicate, or trap verdict is
an input to the count construction.
-/
namespace PisotSpec.SourceChoiceCounting

set_option linter.unusedSectionVars false

noncomputable section
open Classical

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

abbrev Source (A B : Type*) := A → B
abbrev Box (A B : Type*) := A → Finset B
abbrev CountPoly (A B : Type*) := List (ℤ × Box A B)

def points (r : Box A B) : Finset (Source A B) := Fintype.piFinset r
def boxEval (r : Box A B) (x : Source A B) : ℤ := if x ∈ points r then 1 else 0
def boxInter (r s : Box A B) : Box A B := fun a => r a ∩ s a
def polyEval (p : CountPoly A B) (x : Source A B) : ℤ :=
  (p.map fun t => t.1 * boxEval t.2 x).sum
def mass (p : CountPoly A B) : ℤ :=
  (p.map fun t => t.1 * ∏ a, ((t.2 a).card : ℤ)).sum
def neg (p : CountPoly A B) : CountPoly A B := p.map fun t => (-t.1,t.2)
def timesTerm (t : ℤ × Box A B) (q : CountPoly A B) : CountPoly A B :=
  q.map fun u => (t.1*u.1,boxInter t.2 u.2)
def mul : CountPoly A B → CountPoly A B → CountPoly A B
  | [], _ => []
  | t::p, q => timesTerm t q ++ mul p q

theorem boxEval_inter (r s : Box A B) (x : Source A B) :
    boxEval (boxInter r s) x = boxEval r x * boxEval s x := by
  have hr : x ∈ points r ↔ ∀ a, x a ∈ r a := by simp [points]
  have hs : x ∈ points s ↔ ∀ a, x a ∈ s a := by simp [points]
  have hi : x ∈ points (boxInter r s) ↔ x ∈ points r ∧ x ∈ points s := by
    simp [points, boxInter, forall_and]
  by_cases h1 : x ∈ points r <;> by_cases h2 : x ∈ points s <;>
    simp [boxEval, hi, h1, h2]

theorem sum_boxEval (r : Box A B) :
    ∑ x : Source A B, boxEval r x = ∏ a, ((r a).card : ℤ) := by
  classical
  have hfilter : (Finset.univ.filter fun x : Source A B => x ∈ points r) = points r := by ext; simp
  simp only [boxEval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hfilter]
  simp [points, Nat.cast_prod]

theorem polyEval_append (p q : CountPoly A B) (x : Source A B) :
    polyEval (p++q) x = polyEval p x + polyEval q x := by simp [polyEval]

theorem polyEval_neg (p : CountPoly A B) (x : Source A B) :
    polyEval (neg p) x = -polyEval p x := by
  induction p with
  | nil => simp [neg, polyEval]
  | cons t p ih =>
    change -t.1 * boxEval t.2 x + polyEval (neg p) x = -(t.1 * boxEval t.2 x + polyEval p x)
    rw [ih]
    ring

theorem polyEval_timesTerm (t : ℤ × Box A B) (q : CountPoly A B) (x : Source A B) :
    polyEval (timesTerm t q) x = t.1 * boxEval t.2 x * polyEval q x := by
  induction q with
  | nil => simp [timesTerm, polyEval]
  | cons u q ih =>
    simp only [timesTerm, List.map_cons, polyEval, List.sum_cons] at *
    rw [boxEval_inter]
    rw [ih]
    ring

theorem polyEval_mul (p q : CountPoly A B) (x : Source A B) :
    polyEval (mul p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [mul, polyEval]
  | cons t p ih =>
    rw [mul, polyEval_append, polyEval_timesTerm, ih]
    simp only [polyEval, List.map_cons, List.sum_cons]
    ring

/-- The count is computed by local products, not by visiting complete sources. -/
theorem mass_eq_sum (p : CountPoly A B) : mass p = ∑ x : Source A B, polyEval p x := by
  induction p with
  | nil => simp [mass, polyEval]
  | cons t p ih =>
    simp only [mass, List.map_cons, List.sum_cons] at *
    simp only [polyEval, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, sum_boxEval]
    exact congrArg (fun z => t.1 * ∏ a, ((t.2 a).card : ℤ) + z) ih

inductive Expr (A B : Type*) where
  | atom (allowed : Box A B)
  | zero
  | one
  | andE (p q : Expr A B)
  | orE (p q : Expr A B)
  | notE (p : Expr A B)

def eval : Expr A B → Source A B → Bool
  | .atom r, x => decide (x ∈ points r)
  | .zero, _ => false
  | .one, _ => true
  | .andE p q, x => eval p x && eval q x
  | .orE p q, x => eval p x || eval q x
  | .notE p, x => !(eval p x)

def expand : Expr A B → CountPoly A B
  | .atom r => [(1,r)]
  | .zero => []
  | .one => [(1,fun _ => Finset.univ)]
  | .andE p q => mul (expand p) (expand q)
  | .orE p q => expand p ++ expand q ++ neg (mul (expand p) (expand q))
  | .notE p => [(1,fun _ => Finset.univ)] ++ neg (expand p)

theorem eval_expand (e : Expr A B) (x : Source A B) :
    polyEval (expand e) x = if eval e x then 1 else 0 := by
  induction e with
  | atom r => simp [expand, polyEval, boxEval, eval]
  | zero => simp [expand, polyEval, eval]
  | one => simp [expand, polyEval, boxEval, points, eval]
  | andE p q hp hq =>
    rw [expand, polyEval_mul, hp, hq]
    cases h1 : eval p x <;> cases h2 : eval q x <;> simp [eval, h1, h2]
  | orE p q hp hq =>
    simp only [expand, polyEval_append, polyEval_neg, polyEval_mul, hp, hq]
    cases h1 : eval p x <;> cases h2 : eval q x <;> simp [eval, h1, h2]
  | notE p hp =>
    simp only [expand, polyEval_append, polyEval_neg, hp]
    cases h1 : eval p x <;> simp [polyEval, boxEval, points, eval, h1]

def countExpr (e : Expr A B) : ℤ := mass (expand e)

theorem countExpr_eq_card (e : Expr A B) :
    countExpr e = ((Finset.univ.filter fun x : Source A B => eval e x = true).card : ℤ) := by
  rw [countExpr, mass_eq_sum]
  simp_rw [eval_expand]
  simp

def anyExpr (es : List (Expr A B)) : Expr A B := es.foldr Expr.orE Expr.zero

theorem eval_anyExpr (es : List (Expr A B)) (x : Source A B) :
    eval (anyExpr es) x = true ↔ ∃ e ∈ es, eval e x = true := by
  induction es with
  | nil => simp [anyExpr, eval]
  | cons e es ih =>
    change (eval e x || eval (anyExpr es) x) = true ↔ ∃ a ∈ e::es, eval a x = true
    simp [ih]

section Graph
variable {V : Type*} [Fintype V] [DecidableEq V]

def joinVertices (p : V → Expr A B) : Expr A B := anyExpr (Finset.univ.toList.map p)

theorem eval_joinVertices (p : V → Expr A B) (x : Source A B) :
    eval (joinVertices p) x = true ↔ ∃ v, eval (p v) x = true := by
  simp [joinVertices, eval_anyExpr]

def edgeAt (edge : V → V → Expr A B) (x : Source A B) : V → V → Prop :=
  fun u v => eval (edge u v) x = true
def verticesAt (p : V → Expr A B) (x : Source A B) : Finset V :=
  Finset.univ.filter fun v => eval (p v) x = true

theorem mem_verticesAt (p : V → Expr A B) (x : Source A B) (v : V) :
    v ∈ verticesAt p x ↔ eval (p v) x = true := by simp [verticesAt]

theorem mem_advance (edge : V → V → Prop) (bad S : Finset V) (v : V) :
    v ∈ FiniteTrapCore.advance edge bad S ↔
      (v ∈ S ∨ v ∈ bad) ∨ ∃ w ∈ S, edge v w := by
  simp only [FiniteTrapCore.advance, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- The recurrence is over shared source-choice expressions, not observed
source verdicts. Every legal child contributes, including coincidence exits. -/
def escapeExpr (edge : V → V → Expr A B) (bad : V → Expr A B) : ℕ → V → Expr A B
  | 0, _ => Expr.zero
  | k+1, v => Expr.orE (Expr.orE (escapeExpr edge bad k v) (bad v))
      (joinVertices fun w => Expr.andE (edge v w) (escapeExpr edge bad k w))

theorem eval_escapeExpr (edge : V → V → Expr A B) (bad : V → Expr A B)
    (x : Source A B) (k : ℕ) (v : V) :
    eval (escapeExpr edge bad k v) x = true ↔
      v ∈ FiniteTrapCore.escaped (edgeAt edge x) (verticesAt bad x) k := by
  induction k generalizing v with
  | zero => simp [escapeExpr, eval, FiniteTrapCore.escaped]
  | succ k ih =>
    simp only [escapeExpr, eval, Bool.or_eq_true, eval_joinVertices, Bool.and_eq_true, ih]
    rw [FiniteTrapCore.escaped, mem_advance]
    simp only [mem_verticesAt]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨w,he,hw⟩; exact ⟨w,hw,he⟩
    · rintro ⟨w,hw,he⟩; exact ⟨w,he,hw⟩

def reachable (edge : V → V → Prop) (seeds : Finset V) : Finset V :=
  FiniteTrapCore.escaped (fun u v => edge v u) seeds (Fintype.card V)

theorem reachable_root (edge : V → V → Prop) (seeds : Finset V) {v : V} (hv : v ∈ seeds) :
    v ∈ reachable edge seeds := by
  unfold reachable
  rw [← FiniteTrapCore.stable_at_card]
  simp [FiniteTrapCore.escaped, FiniteTrapCore.advance, hv]

theorem reachable_step (edge : V → V → Prop) (seeds : Finset V) {u v : V}
    (hu : u ∈ reachable edge seeds) (he : edge u v) : v ∈ reachable edge seeds := by
  unfold reachable at *
  rw [← FiniteTrapCore.stable_at_card]
  simp only [FiniteTrapCore.escaped, FiniteTrapCore.advance, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨u,hu,he⟩

theorem reachable_iff (edge : V → V → Prop) (seeds : Finset V) (v : V) :
    v ∈ reachable edge seeds ↔ ∃ s ∈ seeds, Relation.ReflTransGen edge s v := by
  constructor
  · have step : ∀ k, ∀ v ∈ FiniteTrapCore.escaped (fun u v => edge v u) seeds k,
        ∃ s ∈ seeds, Relation.ReflTransGen edge s v := by
      intro k
      induction k with
      | zero => simp [FiniteTrapCore.escaped]
      | succ k ih =>
        intro v hv
        simp only [FiniteTrapCore.escaped, FiniteTrapCore.advance, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with (old | root) | ⟨w, hw, hstep⟩
        · exact ih v old
        · exact ⟨v,root,Relation.ReflTransGen.refl⟩
        · obtain ⟨s,hs,path⟩ := ih w hw
          exact ⟨s,hs,path.tail hstep⟩
    exact step _ v
  · rintro ⟨s,hs,path⟩
    induction path with
    | refl => exact reachable_root edge seeds hs
    | tail _ h ih => exact reachable_step edge seeds ih h

/-- A genuinely source-owned obstruction: a closed coincidence-free set with
a state reachable from the declared seeds under the SAME source choices. -/
def HasOwnedTrap (edge : V → V → Expr A B) (bad seeds : V → Expr A B) (x : Source A B) : Prop :=
  ∃ T : Finset V, FiniteTrapCore.ClosedAvoiding (edgeAt edge x) (verticesAt bad x) T ∧
    ∃ v ∈ T, ∃ s ∈ verticesAt seeds x, Relation.ReflTransGen (edgeAt edge x) s v

/-- Reachability and escape both stabilize after |V| layers. Their combination
counts a source once even when it owns many minimal trap components. -/
def ownedExpr (edge : V → V → Expr A B) (bad seeds : V → Expr A B) : Expr A B :=
  joinVertices fun v => Expr.andE
    (escapeExpr (fun u w => edge w u) seeds (Fintype.card V) v)
    (Expr.notE (escapeExpr edge bad (Fintype.card V) v))

theorem eval_ownedExpr (edge : V → V → Expr A B) (bad seeds : V → Expr A B)
    (x : Source A B) : eval (ownedExpr edge bad seeds) x = true ↔ HasOwnedTrap edge bad seeds x := by
  have hform : eval (ownedExpr edge bad seeds) x = true ↔
      ∃ v ∈ reachable (edgeAt edge x) (verticesAt seeds x),
        v ∈ FiniteTrapCore.core (edgeAt edge x) (verticesAt bad x) := by
    simp [ownedExpr, eval_joinVertices, eval, eval_escapeExpr, reachable,
      FiniteTrapCore.core, edgeAt, Bool.eq_false_iff] <;> rfl
  rw [hform]
  constructor
  · rintro ⟨v,hr,hc⟩
    obtain ⟨s,hs,hpath⟩ := (reachable_iff _ _ _).mp hr
    exact ⟨FiniteTrapCore.core _ _,FiniteTrapCore.core_closed _ _,v,hc,s,hs,hpath⟩
  · rintro ⟨T,hT,v,hv,s,hs,hpath⟩
    exact ⟨v,(reachable_iff _ _ _).mpr ⟨s,hs,hpath⟩,
      FiniteTrapCore.closed_subset_core _ _ _ hT hv⟩

/-- Exact NC count: the right hand side is a signed sum of products of LOCAL
choice counts. It contains no unknown per-source trap-count term. -/
theorem owned_count_formula (edge : V → V → Expr A B) (bad seeds : V → Expr A B) :
    ((Finset.univ.filter fun x : Source A B => HasOwnedTrap edge bad seeds x).card : ℤ) =
      mass (expand (ownedExpr edge bad seeds)) := by
  have h := countExpr_eq_card (ownedExpr edge bad seeds)
  simpa only [countExpr, eval_ownedExpr] using h.symm

/-- Domain constraints (for example primitivity) are explicit source
conditions; they are not inferred from the trap or its factor classification. -/
theorem constrained_owned_count (valid : Expr A B) (edge : V → V → Expr A B)
    (bad seeds : V → Expr A B) :
    countExpr (Expr.andE valid (ownedExpr edge bad seeds)) =
      ((Finset.univ.filter fun x : Source A B =>
        eval valid x = true ∧ HasOwnedTrap edge bad seeds x).card : ℤ) := by
  rw [countExpr_eq_card]
  have heq : (Finset.univ.filter fun x : Source A B =>
      eval (Expr.andE valid (ownedExpr edge bad seeds)) x = true) =
      Finset.univ.filter (fun x : Source A B => eval valid x = true ∧ HasOwnedTrap edge bad seeds x) := by
    apply Finset.filter_congr
    intro x hx
    change (eval valid x && eval (ownedExpr edge bad seeds) x) = true ↔ _
    rw [Bool.and_eq_true, eval_ownedExpr]
  rw [heq]

/-- Every counted outcome has a complete rooted certificate: no disconnected
extra component is needed to make its ownership statement true. -/
theorem owned_rooted_certificate (edge : V → V → Expr A B) (bad seeds : V → Expr A B)
    (x : Source A B) (hx : HasOwnedTrap edge bad seeds x) :
    ∃ (T : Finset V) (v : V), FiniteTrapCore.ClosedAvoiding (edgeAt edge x) (verticesAt bad x) T ∧
      v ∈ T ∧ (∀ w ∈ T, Relation.ReflTransGen (edgeAt edge x) v w) ∧
      ∃ s ∈ verticesAt seeds x, Relation.ReflTransGen (edgeAt edge x) s v := by
  obtain ⟨T,hT,v,hv,s,hs,path⟩ := hx
  let U := T.filter fun w => Relation.ReflTransGen (edgeAt edge x) v w
  have hU : FiniteTrapCore.ClosedAvoiding (edgeAt edge x) (verticesAt bad x) U := by
    constructor
    · intro w hw
      exact hT.1 w (Finset.mem_filter.mp hw).1
    · intro w hw z hz
      obtain ⟨hw,reach⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hT.2 w hw z hz,reach.tail hz⟩
  exact ⟨U,v,hU,Finset.mem_filter.mpr ⟨hv,Relation.ReflTransGen.refl⟩,
    fun w hw => (Finset.mem_filter.mp hw).2,s,hs,path⟩

end Graph

/-- Restricting a count to an owner box intersects each local choice set.
For a fixed incidence matrix the owner box selects words of its row counts. -/
theorem restricted_count_formula (e : Expr A B) (owner : Box A B) :
    countExpr (Expr.andE e (Expr.atom owner)) =
      ((expand e).map fun t => t.1 * ∏ a, ((t.2 a ∩ owner a).card : ℤ)).sum := by
  change mass (mul (expand e) [(1,owner)]) = _
  generalize expand e = p
  induction p with
  | nil => simp [mul, mass]
  | cons t p ih =>
    simp only [mul, timesTerm, List.map_cons, List.map_nil, List.singleton_append,
      mul_one, mass, List.sum_cons] at *
    exact congrArg (fun z => t.1 * ∏ a, ((t.2 a ∩ owner a).card : ℤ) + z) ih

def chooseAt (a : A) (allowed : Finset B) : Expr A B :=
  Expr.atom (fun b => if b = a then allowed else Finset.univ)

theorem eval_chooseAt (a : A) (allowed : Finset B) (x : Source A B) :
    eval (chooseAt a allowed) x = true ↔ x a ∈ allowed := by
  simp only [chooseAt, eval, decide_eq_true_eq, points, Fintype.mem_piFinset]
  constructor
  · intro h
    simpa using h a
  · intro h b
    by_cases hb : b = a
    · subst b; simpa using h
    · simp [hb]

/-- Exact first-choice descent. No branch is weighted by a measured trap
frequency: each branch is evaluated by the same finite expression recurrence. -/
theorem count_split_choice (e : Expr A B) (a : A) (allowed : Finset B) :
    countExpr (Expr.andE e (chooseAt a allowed)) =
      ∑ b ∈ allowed, countExpr (Expr.andE e (chooseAt a {b})) := by
  simp only [countExpr, mass_eq_sum]
  simp_rw [eval_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have h (s : Finset B) : eval (Expr.andE e (chooseAt a s)) x = true ↔
      eval e x = true ∧ x a ∈ s := by simp [eval, eval_chooseAt]
  simp only [Bool.cond_eq_ite, h]
  by_cases he : eval e x = true <;> simp [he, Finset.sum_ite_eq']

/-- Conflicting emissions from the same source control have zero ownership
count. This enforces a single source across all uses of a local action. -/
theorem incompatible_choices_zero (e : Expr A B) (a : A) (b c : B) (hbc : b ≠ c) :
    countExpr (Expr.andE e (Expr.andE (chooseAt a {b}) (chooseAt a {c}))) = 0 := by
  rw [countExpr_eq_card]
  have hempty : (Finset.univ.filter fun x : Source A B =>
      eval (Expr.andE e (Expr.andE (chooseAt a {b}) (chooseAt a {c}))) x = true) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval, Bool.and_eq_true,
      eval_chooseAt, Finset.mem_singleton] at hx
    exact hbc (hx.2.1.symm.trans hx.2.2)
  rw [hempty]
  simp

/-- Exact entry rule when new local choices become available. Every summand
is evaluated by the explicit box polynomial, not by a trap-classifier oracle. -/
theorem count_new_choices (e : Expr A B) (a : A) (old new : Finset B) (h : old ⊆ new) :
    countExpr (Expr.andE e (chooseAt a new)) =
      countExpr (Expr.andE e (chooseAt a old)) +
        ∑ b ∈ new \ old, countExpr (Expr.andE e (chooseAt a {b})) := by
  rw [count_split_choice, count_split_choice]
  have hs := Finset.sum_sdiff h
    (f := fun b => countExpr (Expr.andE e (chooseAt a {b})))
  omega

section Ownership
variable {O : Type*} [Fintype O] [DecidableEq O]

/-- The original incidence data are read from the chosen images, control by
control. No overlap-graph factor is substituted for this owner. -/
def ownerOf (rowOf : A → B → O) (x : Source A B) : A → O := fun a => rowOf a (x a)
def ownerBox (rowOf : A → B → O) (m : A → O) : Box A B :=
  fun a => Finset.univ.filter fun b => rowOf a b = m a

theorem eval_ownerBox (rowOf : A → B → O) (m : A → O) (x : Source A B) :
    eval (Expr.atom (ownerBox rowOf m)) x = true ↔ ownerOf rowOf x = m := by
  simp only [eval, decide_eq_true_eq, points, Fintype.mem_piFinset, ownerBox,
    Finset.mem_filter, Finset.mem_univ, true_and, ownerOf, funext_iff]

/-- The image capacity of one owner is a product of row-local choice counts. -/
theorem owner_capacity (rowOf : A → B → O) (m : A → O) :
    countExpr (Expr.atom (ownerBox rowOf m)) =
      ∏ a, ((Finset.univ.filter fun b => rowOf a b = m a).card : ℤ) := by
  simp [countExpr, expand, mass, ownerBox]

/-- Exact owner partition, with one unit throughout: labelled source choices.
No component count or arbitrary witness multiplicity enters this identity. -/
theorem count_partition_by_owner (e : Expr A B) (rowOf : A → B → O) :
    countExpr e = ∑ m : A → O, countExpr (Expr.andE e (Expr.atom (ownerBox rowOf m))) := by
  simp only [countExpr, mass_eq_sum]
  simp_rw [eval_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have h (m : A → O) : eval (Expr.andE e (Expr.atom (ownerBox rowOf m))) x = true ↔
      eval e x = true ∧ ownerOf rowOf x = m := by
    change (eval e x && eval (Expr.atom (ownerBox rowOf m)) x) = true ↔ _
    rw [Bool.and_eq_true, eval_ownerBox]
  simp only [h]
  by_cases he : eval e x = true <;> simp [he]

end Ownership

/-- The exhaustion step requires a SOURCE-PRESERVING sound construction,
plus equality of independently supplied exact counts. It does not assume
that every obstruction is already eligible; that is the conclusion. -/
theorem source_preserving_exhaustion (bad constructed : Expr A B)
    (eligible : Source A B → Prop)
    (sound : ∀ x, eval constructed x = true → eval bad x = true ∧ eligible x)
    (counts : countExpr constructed = countExpr bad) :
    ∀ x, eval bad x = true → eligible x := by
  classical
  let C := Finset.univ.filter fun x : Source A B => eval constructed x = true
  let T := Finset.univ.filter fun x : Source A B => eval bad x = true
  have hsub : C ⊆ T := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sound x (Finset.mem_filter.mp hx).2).1⟩
  have hcard : C.card = T.card := by
    have hc := countExpr_eq_card constructed
    have ht := countExpr_eq_card bad
    rw [hc,ht] at counts
    exact_mod_cast counts
  have heq : C = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x hx
  have ht : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have hc : x ∈ C := heq.symm ▸ ht
  exact (sound x (Finset.mem_filter.mp hc).2).2

end
end PisotSpec.SourceChoiceCounting
