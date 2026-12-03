import Foundations.Substitutions.Dynamics.SubstGuardedGraph

/-!
# Ownership inventory and the image-length entry rule

Lean check of the on-paper results at the end of the Codex session of 2026-11-17 (UTC):

* **Weighted inventory** (`weighted_count`). Give every local choice `b` at control `a` a weight
  `wt a b` in a commutative ring. Replacing each local cardinality `|Q_a|` in the signed box sum by
  `Σ_{b ∈ Q_a} wt a b` gives exactly `Σ_{x counted} Π_a wt a (x a)`. With `wt a w = Π_b Y_{ba}^{|w|_b}`
  this is the ownership inventory `Z(Y)`: `Z(1)` is the count, the coefficient of `Y^M` is the number
  of counted sources owned by the matrix `M`.
* **First-new-image entry rule** (`firstNew`, `box_entry`, `count_entry`). When the allowed local
  choices grow from `old` to `new`, the increment of a box `Π_a u_a - Π_a v_a` is
  `Σ_a (u_a - v_a) Π_{b<a} v_b Π_{b>a} u_b`: every new source is assigned to its first control using a
  newly available choice. Summed over the signed boxes this is the exact entry count.
* **Census seed policy** (`designSeed`, `census_count`). The native census counts a source when some
  closed non-coincident set is reachable from an aligned seed `(a, b, 0)`, `a ≠ b`; that is
  `OwnedTrapU` with `designSeed`, and its count is the signed product sum on any large enough carrier.

None of this is the growth law or the reducible-ownership identity; it fixes what those must match.
-/

namespace PisotSpec.SourceChoiceCounting

noncomputable section

open Classical

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {R : Type*} [CommRing R]

/-- Weighted mass of a signed box polynomial: local cardinalities replaced by local weight sums. -/
def wmass (wt : A → B → R) (p : CountPoly A B) : R :=
  (p.map fun t => (t.1 : R) * ∏ a, ∑ b ∈ t.2 a, wt a b).sum

theorem wsum_box (wt : A → B → R) (r : Box A B) :
    ∑ x : Source A B, ((boxEval r x : ℤ) : R) * ∏ a, wt a (x a) = ∏ a, ∑ b ∈ r a, wt a b := by
  have h : ∀ x : Source A B, ((boxEval r x : ℤ) : R) * ∏ a, wt a (x a) =
      if x ∈ points r then ∏ a, wt a (x a) else 0 := by
    intro x
    unfold boxEval
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  symm
  exact Finset.prod_univ_sum (fun a => r a) (fun a b => wt a b)

theorem wmass_eq_sum (wt : A → B → R) (p : CountPoly A B) :
    wmass wt p = ∑ x : Source A B, ((polyEval p x : ℤ) : R) * ∏ a, wt a (x a) := by
  induction p with
  | nil => simp [wmass, polyEval]
  | cons t p ih =>
    have hx : ∀ x : Source A B, ((polyEval (t :: p) x : ℤ) : R) * ∏ a, wt a (x a) =
        (t.1 : R) * (((boxEval t.2 x : ℤ) : R) * ∏ a, wt a (x a)) +
          ((polyEval p x : ℤ) : R) * ∏ a, wt a (x a) := by
      intro x
      simp only [polyEval, List.map_cons, List.sum_cons]
      push_cast
      ring
    simp_rw [hx]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, wsum_box, ← ih]
    simp [wmass]

/-- **Ownership inventory.** The weighted signed box sum is the weighted enumeration of exactly the
counted sources. No per-source verdict is an input; each source contributes once. -/
theorem weighted_count (wt : A → B → R) (e : Expr A B) :
    wmass wt (expand e) =
      ∑ x ∈ Finset.univ.filter (fun x : Source A B => eval e x = true), ∏ a, wt a (x a) := by
  rw [wmass_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_expand]
  split_ifs <;> simp

/-- First-new-choice increment for a list of (old, new) local counts. -/
def firstNew : List (ℤ × ℤ) → ℤ
  | [] => 0
  | t :: rest => (t.2 - t.1) * (rest.map Prod.snd).prod + t.1 * firstNew rest

theorem prod_sub_prod_eq_firstNew (l : List (ℤ × ℤ)) :
    (l.map Prod.snd).prod - (l.map Prod.fst).prod = firstNew l := by
  induction l with
  | nil => simp [firstNew]
  | cons t rest ih =>
    simp only [List.map_cons, List.prod_cons, firstNew]
    rw [← ih]
    ring

/-- **Entry rule for one box.** Controls are ordered (`Fin n`); a source of the larger box outside the
smaller one is assigned to its first control using a new choice. -/
theorem box_entry {n : ℕ} (old new : Box (Fin n) B) :
    ∏ a, ((new a).card : ℤ) - ∏ a, ((old a).card : ℤ) =
      firstNew (List.ofFn fun a => (((old a).card : ℤ), ((new a).card : ℤ))) := by
  rw [← prod_sub_prod_eq_firstNew, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn]
  rfl

theorem restricted_mass_entry {n : ℕ} (p : CountPoly (Fin n) B) (old new : Box (Fin n) B) :
    (p.map fun t => t.1 * ∏ a, ((t.2 a ∩ new a).card : ℤ)).sum -
        (p.map fun t => t.1 * ∏ a, ((t.2 a ∩ old a).card : ℤ)).sum =
      (p.map fun t => t.1 * firstNew (List.ofFn fun a =>
        (((t.2 a ∩ old a).card : ℤ), ((t.2 a ∩ new a).card : ℤ)))).sum := by
  induction p with
  | nil => simp
  | cons t p ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih, ← box_entry (fun a => t.2 a ∩ old a) (fun a => t.2 a ∩ new a)]
    ring

/-- **Exact entry count.** Enlarging the allowed local choices from `old` to `new` changes the count of
an expression by the signed sum of first-new-choice increments of its boxes. -/
theorem count_entry {n : ℕ} (e : Expr (Fin n) B) (old new : Box (Fin n) B) :
    countExpr (Expr.andE e (Expr.atom new)) - countExpr (Expr.andE e (Expr.atom old)) =
      ((expand e).map fun t => t.1 * firstNew (List.ofFn fun a =>
        (((t.2 a ∩ old a).card : ℤ), ((t.2 a ∩ new a).card : ℤ)))).sum := by
  rw [restricted_count_formula, restricted_count_formula, restricted_mass_entry]

end

end PisotSpec.SourceChoiceCounting

namespace PisotSpec.SubstGraph

open PisotSpec.SourceChoiceCounting PisotSpec.Subst Classical

noncomputable section

variable {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-- The census seed policy: aligned states on two distinct letters, for every source. -/
def designSeed (s : Overlap n) (_x : Source (Fin n) B) : Prop := s.1 ≠ s.2.1 ∧ s.2.2 = 0

/-- **The census predicate has the exact signed-product count.** A source is counted when some finite
non-coincident child-closed set contains a state reachable from an aligned seed; seeds that also reach
a coincidence do not disqualify it. -/
theorem census_count (word : B → List (Fin n)) (β : ℝ) (ℓ : Fin n → ℝ) :
    ∃ C₀ : Finset (Overlap n), ∀ C' : Finset (Overlap n), C₀ ⊆ C' →
      ((Finset.univ.filter fun x : Source (Fin n) B =>
          OwnedTrapU word β ℓ designSeed x).card : ℤ) =
        mass (expand (ownedExpr (edge word β ℓ C') (bad word β ℓ C') (seedsOf C' designSeed))) :=
  owned_count_unbounded word β ℓ designSeed

end

end PisotSpec.SubstGraph
