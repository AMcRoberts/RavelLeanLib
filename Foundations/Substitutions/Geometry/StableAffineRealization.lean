import Mathlib
import Foundations.WordSubstitution
import Foundations.Substitutions.Dynamics.ExactQCarrier
import Foundations.Spectral.PerronCoordinate

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open scoped BigOperators Topology

/-! Exact geometric realization from a stable affine action

This file starts the geometric-realization leg independently of Condition F
and CSY.  A dominant-contracting substitution supplies a finite prefix--suffix edge system,
an exact representation space (archimedean in the unit case and adelic in the
non-unit case), and a strictly contractive multiplication action.  The first
kernel-checked task is to turn every infinite address into the convergent
affine series that is the Rauzy realization and prove its shift equation.
-/

namespace Foundations.Substitutions.Geometry
namespace StableAffineRealization

/-! Mathematically, `StableAction` abstracts multiplication by the contracting
conjugates of the dominant-contracting number.  `EdgeSystem` supplies the prefix--suffix digits, and the
infinite address map is the convergent Rauzy/Arnoux--Ito affine series.  In the non-unit
case the same series is evaluated in the product of the stable Archimedean and selected
finite-place factors used by Minervino--Thuswaldner. -/

/-- Exact stable action used by every archimedean or adelic realization.
The norm may be chosen to fit the algebraic stable block; no rectangular or
coordinatewise infinity norm is privileged. -/
structure StableAction (E : Type*) [NormedAddCommGroup E]
    [CompleteSpace E] where
  action : E →ₜ+ E
  ratio : ℝ
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1
  norm_action_le : ∀ x, ‖action x‖ ≤ ratio * ‖x‖

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

namespace StableAction

/-- Product action for mixed representation spaces.  In particular the
left factor may be archimedean and the right factor a finite product of
local fields: only their additive topology and norm are shared. -/
def prod {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (S : StableAction E) (T : StableAction F) : StableAction (E × F) where
  action := S.action.prodMap T.action
  ratio := max S.ratio T.ratio
  ratio_nonneg := le_max_of_le_left S.ratio_nonneg
  ratio_lt_one := max_lt S.ratio_lt_one T.ratio_lt_one
  norm_action_le x := by
    rw [Prod.norm_def]
    apply max_le
    · calc
        ‖S.action x.1‖ ≤ S.ratio * ‖x.1‖ := S.norm_action_le _
        _ ≤ max S.ratio T.ratio * max ‖x.1‖ ‖x.2‖ := by
          exact mul_le_mul (le_max_left _ _) (le_max_left _ _)
            (norm_nonneg _) (le_max_of_le_left S.ratio_nonneg)
    · calc
        ‖T.action x.2‖ ≤ T.ratio * ‖x.2‖ := T.norm_action_le _
        _ ≤ max S.ratio T.ratio * max ‖x.1‖ ‖x.2‖ := by
          exact mul_le_mul (le_max_right _ _) (le_max_right _ _)
            (norm_nonneg _) (le_max_of_le_right T.ratio_nonneg)

def iterate (S : StableAction E) : ℕ → E → E
  | 0, x => x
  | n + 1, x => S.action (iterate S n x)

@[simp] theorem iterate_zero (S : StableAction E) (x : E) :
    S.iterate 0 x = x := rfl

@[simp] theorem iterate_succ (S : StableAction E) (n : ℕ) (x : E) :
    S.iterate (n + 1) x = S.action (S.iterate n x) := rfl

theorem iterate_add (S : StableAction E) (n : ℕ) (x y : E) :
    S.iterate n (x + y) = S.iterate n x + S.iterate n y := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [iterate_succ, ih]
      exact S.action.map_add _ _

theorem iterate_action (S : StableAction E) (n : ℕ) (x : E) :
    S.iterate n (S.action x) = S.iterate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iterate_succ, ih]

theorem norm_iterate_apply_le (S : StableAction E) (n : ℕ) (x : E) :
    ‖S.iterate n x‖ ≤ S.ratio ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        ‖S.iterate (n + 1) x‖ = ‖S.action (S.iterate n x)‖ := rfl
        _ ≤ S.ratio * ‖S.iterate n x‖ := S.norm_action_le _
        _ ≤ S.ratio * (S.ratio ^ n * ‖x‖) :=
          mul_le_mul_of_nonneg_left ih S.ratio_nonneg
        _ = S.ratio ^ (n + 1) * ‖x‖ := by rw [pow_succ]; ring

theorem iterate_mem_of_invariant
    (S : StableAction E) (L : AddSubgroup E)
    (hinvariant : ∀ x, x ∈ L → S.action x ∈ L)
    {x : E} (hx : x ∈ L) :
    ∀ n, S.iterate n x ∈ L := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
      exact hinvariant _ ih

theorem iterate_zero_vector (S : StableAction E) (n : ℕ) :
    S.iterate n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [StableAction.iterate_succ, ih]
      exact S.action.map_zero

end StableAction

/-! A scalar contraction is a generic instance of the stable-action law. -/

def scalarStableAction (beta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1) :
    StableAction ℝ where
  action := {
    toAddMonoidHom := {
      toFun := fun x => beta * x
      map_zero' := by simp
      map_add' := by simp [mul_add]
    }
    continuous_toFun := by fun_prop
  }
  ratio := beta
  ratio_nonneg := hbeta0
  ratio_lt_one := hbeta1
  norm_action_le := by
    intro x
    change |beta * x| ≤ beta * |x|
    simp [abs_mul, abs_of_nonneg hbeta0]

theorem scalarStableAction_iterate
    (beta : ℝ) (hbeta0 : 0 ≤ beta) (hbeta1 : beta < 1)
    (n : ℕ) (x : ℝ) :
    (scalarStableAction beta hbeta0 hbeta1).iterate n x = beta ^ n * x := by
  induction n with
  | zero => simp [scalarStableAction]
  | succ n ih =>
      change beta * (scalarStableAction beta hbeta0 hbeta1).iterate n x =
        beta ^ (n + 1) * x
      rw [ih, pow_succ]
      ring

/-- A finite labeled edge system.  Source/target compatibility is geometric
provenance; convergence uses only finiteness of the translation alphabet. -/
structure EdgeSystem (E : Type*) [NormedAddCommGroup E]
    (Vertex Edge : Type*) [Fintype Edge] where
  source : Edge → Vertex
  target : Edge → Vertex
  translation : Edge → E

/-- Infinite compatible prefix--suffix history beginning at `start`. -/
structure Address {Vertex Edge : Type*} [Fintype Edge]
    (G : EdgeSystem E Vertex Edge) (start : Vertex) where
  edge : ℕ → Edge
  source_zero : G.source (edge 0) = start
  compatible : ∀ n, G.target (edge n) = G.source (edge (n + 1))

variable {Vertex Edge : Type*} [Fintype Edge]

/-- A finite translation bound, deliberately computable from the edge data. -/
noncomputable def EdgeSystem.translationBound (G : EdgeSystem E Vertex Edge) : ℝ :=
  ∑ e : Edge, ‖G.translation e‖

theorem EdgeSystem.norm_translation_le_bound (G : EdgeSystem E Vertex Edge)
    (e : Edge) : ‖G.translation e‖ ≤ G.translationBound := by
  classical
  exact Finset.single_le_sum (fun i _ => norm_nonneg (G.translation i)) (Finset.mem_univ e)

/-- The `n`th affine contribution of an address. -/
def addressTerm (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge : ℕ → Edge) (n : ℕ) : E :=
  S.iterate n (G.translation (edge n))

theorem norm_addressTerm_le (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge : ℕ → Edge) (n : ℕ) :
    ‖addressTerm S G edge n‖ ≤ S.ratio ^ n * G.translationBound := by
  exact (S.norm_iterate_apply_le n _).trans
    (mul_le_mul_of_nonneg_left (G.norm_translation_le_bound (edge n))
      (pow_nonneg S.ratio_nonneg n))

theorem summable_addressTerm (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge : ℕ → Edge) :
    Summable (addressTerm S G edge) := by
  apply Summable.of_norm
  exact ((summable_geometric_of_lt_one S.ratio_nonneg S.ratio_lt_one).mul_right
    G.translationBound).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_addressTerm_le S G edge)

/-- Exact Rauzy/adelic realization of an infinite prefix--suffix history. -/
noncomputable def realize (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge : ℕ → Edge) : E :=
  ∑' n, addressTerm S G edge n

theorem realize_eq_translation_add_action_tail (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge : ℕ → Edge) :
    realize S G edge = G.translation (edge 0) +
      S.action (realize S G (fun n => edge (n + 1))) := by
  unfold realize
  rw [(summable_addressTerm S G edge).tsum_eq_zero_add]
  simp only [addressTerm, StableAction.iterate_zero]
  change G.translation (edge 0) +
      (∑' b, S.iterate (b + 1) (G.translation (edge (b + 1)))) =
    G.translation (edge 0) +
      S.action (∑' n, addressTerm S G (fun k => edge (k + 1)) n)
  rw [(summable_addressTerm S G (fun n => edge (n + 1))).map_tsum
    S.action S.action.continuous]
  congr 1

/-! A finite-cut form of the address equation.  This is the bookkeeping law
needed by the non-unit collar: after `n` edges, the unresolved history is one
contracted tail, while everything before the cut is an explicit finite sum. -/

theorem realize_eq_sum_range_add_iterate_tail (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge : ℕ → Edge) (n : ℕ) :
    realize S G edge =
      (∑ k ∈ Finset.range n, S.iterate k (G.translation (edge k))) +
        S.iterate n (realize S G (fun j => edge (j + n))) := by
  induction n generalizing edge with
  | zero => simp
  | succ n ih =>
      rw [realize_eq_translation_add_action_tail S G edge]
      rw [ih (edge := fun j => edge (j + 1))]
      rw [Finset.sum_range_succ]
      rw [StableAction.iterate_succ, map_add]
      rw [← Finset.sum_range_succ]
      rw [Finset.sum_range_succ']
      rw [map_sum]
      simp_rw [← StableAction.iterate_succ]
      simp only [StableAction.iterate_zero, Nat.add_assoc]
      abel

theorem realize_eq_sum_range_of_eventually_zero_translation
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge : ℕ → Edge) (N : ℕ)
    (hzero : ∀ n, N ≤ n → G.translation (edge n) = 0) :
    realize S G edge =
      ∑ k ∈ Finset.range N, S.iterate k (G.translation (edge k)) := by
  rw [realize_eq_sum_range_add_iterate_tail S G edge N]
  have htail : realize S G (fun j => edge (j + N)) = 0 := by
    have hterms : (fun j => addressTerm S G (fun q => edge (q + N)) j) =
        (fun _ => 0) := by
      funext j
      unfold addressTerm
      rw [hzero (j + N) (by omega)]
      exact StableAction.iterate_zero_vector S j
    unfold realize
    rw [hterms, tsum_zero]
  rw [htail, StableAction.iterate_zero_vector, add_zero]

/-! A bounded affine tail recurrence has a unique convergent realization.
This is the analytic bridge used by the recursive occurrence carrier: it
does not depend on a preferred coordinate shape. -/

theorem affine_recurrence_eq_tsum
    (S : StableAction E) (term state : ℕ → E)
    (hstate : ∃ B : ℝ, ∀ n, ‖state n‖ ≤ B)
    (hrec : ∀ n, state n = term n + S.action (state (n + 1))) :
    state 0 = ∑' n, S.iterate n (term n) := by
  obtain ⟨B, hB⟩ := hstate
  have hBnonneg : 0 ≤ B := le_trans (norm_nonneg (state 0)) (hB 0)
  have hfinite : ∀ n, state 0 =
      (∑ k ∈ Finset.range n, S.iterate k (term k)) +
        S.iterate n (state n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [ih, Finset.sum_range_succ, StableAction.iterate_succ, hrec n,
          StableAction.iterate_add, StableAction.iterate_action]
        abel
  have htail : Filter.Tendsto (fun n => S.iterate n (state n))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Filter.Tendsto (fun n => S.ratio ^ n * B)
        Filter.atTop (nhds 0) :=
      by simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          S.ratio_nonneg S.ratio_lt_one).mul_const B
    refine squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _)) ?_ hpow
    exact Filter.Eventually.of_forall (fun n =>
      (S.norm_iterate_apply_le n (state n)).trans
        (mul_le_mul_of_nonneg_left (hB n) (pow_nonneg S.ratio_nonneg n)))
  have hterm : ∀ n, ‖term n‖ ≤ B + S.ratio * B := by
    intro n
    have hrewrite : term n = state n - S.action (state (n + 1)) := by
      rw [hrec n]
      abel
    rw [hrewrite]
    calc
      ‖state n - S.action (state (n + 1))‖ ≤
          ‖state n‖ + ‖S.action (state (n + 1))‖ := norm_sub_le _ _
      _ ≤ B + S.ratio * B := by
        exact add_le_add (hB n)
          ((S.norm_action_le _).trans
            (mul_le_mul_of_nonneg_left (hB (n + 1)) S.ratio_nonneg))
  have hsum_terms : Summable (fun n => S.iterate n (term n)) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one S.ratio_nonneg S.ratio_lt_one).mul_right
        (B + S.ratio * B))
    intro n
    exact (S.norm_iterate_apply_le n (term n)).trans
      (mul_le_mul_of_nonneg_left (hterm n) (pow_nonneg S.ratio_nonneg n))
  have hsum : Filter.Tendsto (fun n =>
      ∑ k ∈ Finset.range n, S.iterate k (term k))
      Filter.atTop (nhds (∑' n, S.iterate n (term n))) := by
    exact hsum_terms.hasSum.tendsto_sum_nat
  have htotal : Filter.Tendsto (fun n =>
      (∑ k ∈ Finset.range n, S.iterate k (term k)) +
        S.iterate n (state n)) Filter.atTop
      (nhds (∑' n, S.iterate n (term n))) := by
    simpa using hsum.add htail
  have hconst : Filter.Tendsto (fun _ : ℕ => state 0)
      Filter.atTop (nhds (state 0)) := tendsto_const_nhds
  have htotal' : Filter.Tendsto (fun n =>
      (∑ k ∈ Finset.range n, S.iterate k (term k)) +
        S.iterate n (state n)) Filter.atTop (nhds (state 0)) := by
    apply hconst.congr'
    exact Filter.Eventually.of_forall (fun n => hfinite n)
  exact tendsto_nhds_unique htotal' htotal

/-! ### Difference cocycles and overlap

The geometric overlap question is most naturally expressed by subtracting
two address equations.  This avoids choosing a round or rectangular model:
the only data are the stable action and the two edge histories. -/

/-- The termwise affine difference between two address histories. -/
def addressDifferenceTerm (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge₁ edge₂ : ℕ → Edge) (n : ℕ) : E :=
  addressTerm S G edge₁ n - addressTerm S G edge₂ n

theorem summable_addressDifferenceTerm (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (edge₁ edge₂ : ℕ → Edge) :
    Summable (addressDifferenceTerm S G edge₁ edge₂) := by
  exact (summable_addressTerm S G edge₁).sub
    (summable_addressTerm S G edge₂)

/-- The difference of two realizations is the sum of their affine difference
terms.  Consequently, equality of realizations is exactly vanishing of this
difference cocycle's total sum. -/
theorem realize_sub_realize_eq_tsum_addressDifferenceTerm
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge₁ edge₂ : ℕ → Edge) :
    realize S G edge₁ - realize S G edge₂ =
      ∑' n, addressDifferenceTerm S G edge₁ edge₂ n := by
  unfold realize addressDifferenceTerm
  exact ((summable_addressTerm S G edge₁).tsum_sub
    (summable_addressTerm S G edge₂)).symm

/-- Two addresses realize the same point exactly when their affine difference
cocycle has zero total sum. -/
theorem realize_eq_iff_tsum_addressDifferenceTerm_eq_zero
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge₁ edge₂ : ℕ → Edge) :
    realize S G edge₁ = realize S G edge₂ ↔
      (∑' n, addressDifferenceTerm S G edge₁ edge₂ n) = 0 := by
  rw [← sub_eq_zero, realize_sub_realize_eq_tsum_addressDifferenceTerm]

/-- The difference cocycle satisfies the affine tail recurrence. -/
theorem realize_difference_eq_translation_difference_add_action_tail_difference
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (edge₁ edge₂ : ℕ → Edge) :
    realize S G edge₁ - realize S G edge₂ =
      (G.translation (edge₁ 0) - G.translation (edge₂ 0)) +
        S.action (realize S G (fun n => edge₁ (n + 1)) -
          realize S G (fun n => edge₂ (n + 1))) := by
  rw [realize_eq_translation_add_action_tail S G edge₁,
    realize_eq_translation_add_action_tail S G edge₂, map_sub]
  abel

namespace Address

/-- Vertex state obtained by repeatedly following an explicitly supplied
outgoing-edge selector. -/
def chosenVertex {G : EdgeSystem E Vertex Edge}
    (choose : Vertex → Edge) (v : Vertex) : ℕ → Vertex
  | 0 => v
  | n + 1 => G.target (choose (chosenVertex (G := G) choose v n))

/-- The edge sequence generated by the same explicit selector. -/
def chosenEdge {G : EdgeSystem E Vertex Edge}
    (choose : Vertex → Edge) (v : Vertex) (n : ℕ) : Edge :=
  choose (chosenVertex (G := G) choose v n)

/-- An explicit outgoing-edge selector constructs a valid infinite address
without any choice principle. -/
def fromChoice {G : EdgeSystem E Vertex Edge}
    (choose : Vertex → Edge)
    (hchoose : ∀ v, G.source (choose v) = v) (v : Vertex) :
    Address G v where
  edge := chosenEdge choose v
  source_zero := by
    simpa [chosenEdge, chosenVertex] using hchoose v
  compatible := by
    intro n
    change G.target (choose (chosenVertex (G := G) choose v n)) =
      G.source (choose (chosenVertex (G := G) choose v (n + 1)))
    rw [hchoose]
    rfl

theorem exists_address_of_explicit_choice
    {G : EdgeSystem E Vertex Edge}
    (choose : Vertex → Edge)
    (hchoose : ∀ v, G.source (choose v) = v) (v : Vertex) :
    Nonempty (Address G v) :=
  ⟨fromChoice choose hchoose v⟩

/-- Remove the first edge.  Compatibility makes the new initial vertex the
target of the removed edge. -/
def tail {G : EdgeSystem E Vertex Edge} {start : Vertex} (p : Address G start) :
    Address G (G.target (p.edge 0)) where
  edge n := p.edge (n + 1)
  source_zero := (p.compatible 0).symm
  compatible n := p.compatible (n + 1)

/-- Prefix a compatible history by one edge. -/
def prepend {G : EdgeSystem E Vertex Edge} (e : Edge)
    (p : Address G (G.target e)) :
    Address G (G.source e) where
  edge
    | 0 => e
    | n + 1 => p.edge n
  source_zero := rfl
  compatible
    | 0 => p.source_zero.symm
    | n + 1 => p.compatible n

@[simp] theorem tail_edge {G : EdgeSystem E Vertex Edge}
    {start : Vertex} (p : Address G start) (n : ℕ) :
    p.tail.edge n = p.edge (n + 1) := rfl

@[simp] theorem prepend_edge_zero {G : EdgeSystem E Vertex Edge}
    (e : Edge) (p : Address G (G.target e)) :
    (prepend e p).edge 0 = e := rfl

@[simp] theorem prepend_edge_succ {G : EdgeSystem E Vertex Edge}
    (e : Edge) (p : Address G (G.target e)) (n : ℕ) :
    (prepend e p).edge (n + 1) = p.edge n := rfl

theorem realize_prepend_eq_translation_add_action
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (e : Edge) (p : Address G (G.target e)) :
    realize S G (p.prepend e).edge =
      G.translation e + S.action (realize S G p.edge) := by
  rw [realize_eq_translation_add_action_tail S G (p.prepend e).edge]
  rfl

theorem realize_prepend_zero_eq_action
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (e : Edge) (p : Address G (G.target e))
    (hzero : G.translation e = 0) :
    realize S G (p.prepend e).edge = S.action (realize S G p.edge) := by
  rw [realize_prepend_eq_translation_add_action S G e p, hzero, zero_add]

end Address

/-- The graph-directed Rauzy tile at a vertex, defined without assuming any
separation, covering, or boundary theorem. -/
def tile (S : StableAction E) (G : EdgeSystem E Vertex Edge) (v : Vertex) : Set E :=
  {x | ∃ p : Address G v, realize S G p.edge = x}

/-- Exact graph-directed set equation.  This is the first geometric
realization theorem: the symbolic prefix decomposition becomes the affine
tile decomposition, with no privileged Euclidean shape. -/
theorem mem_tile_iff_first_edge (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v : Vertex) (x : E) :
    x ∈ tile S G v ↔
      ∃ e : Edge, G.source e = v ∧ ∃ y ∈ tile S G (G.target e),
        x = G.translation e + S.action y := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.edge 0, p.source_zero, realize S G p.tail.edge, ?_, ?_⟩
    · exact ⟨p.tail, rfl⟩
    · exact realize_eq_translation_add_action_tail S G p.edge
  · rintro ⟨e, he, y, ⟨p, hp⟩, hxy⟩
    subst y
    subst v
    refine ⟨p.prepend e, ?_⟩
    rw [realize_eq_translation_add_action_tail]
    simpa using hxy.symm

/-- Extensional graph-directed fixed-point equation for the whole tile
family. -/
theorem tile_eq_affine_first_edge_union (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v : Vertex) :
    tile S G v = {x | ∃ e : Edge, G.source e = v ∧
      ∃ y ∈ tile S G (G.target e), x = G.translation e + S.action y} := by
  ext x
  exact mem_tile_iff_first_edge S G v x

/-! ### The difference attractor

The set of differences of two graph-directed realizations is the exact
contact object.  Its zero fibre is not a heuristic notion of crossing: it is
precisely the existence of two addresses with equal realized point.  This is
the shape-independent analogue of the finite voltage/holonomy residual. -/

/-- Differences of two realized addresses, retaining both endpoint vertices.
The two vertices need not agree: this is what permits contacts between
different graph-directed tile pieces. -/
def differenceTile (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (v w : Vertex) : Set E :=
  {z | ∃ p : Address G v, ∃ q : Address G w,
    realize S G p.edge - realize S G q.edge = z}

/-- Membership in the difference attractor is exactly a pair of address
realizations with the prescribed displacement. -/
theorem mem_differenceTile_iff (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v w : Vertex) (z : E) :
    z ∈ differenceTile S G v w ↔
      ∃ p : Address G v, ∃ q : Address G w,
        realize S G p.edge - realize S G q.edge = z := by
  rfl

/-- The zero fibre of the difference attractor is exactly the set of points
having one realization from each of the two endpoint tiles. -/
theorem zero_mem_differenceTile_iff (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v w : Vertex) :
    0 ∈ differenceTile S G v w ↔
      ∃ x : E, x ∈ tile S G v ∧ x ∈ tile S G w := by
  constructor
  · rintro ⟨p, q, hpq⟩
    refine ⟨realize S G p.edge, ⟨p, rfl⟩, ?_⟩
    refine ⟨q, ?_⟩
    exact (sub_eq_zero.mp hpq).symm
  · rintro ⟨x, ⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨p, q, ?_⟩
    rw [hp, hq]
    exact sub_self x

/-- Graph-directed fixed-point equation for the difference attractor.  A pair
of first edges contributes the translation difference, while the common
stable action carries the difference of the two tails. -/
theorem mem_differenceTile_iff_first_edges (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v w : Vertex) (z : E) :
    z ∈ differenceTile S G v w ↔
      ∃ e f : Edge, G.source e = v ∧ G.source f = w ∧
        ∃ y ∈ differenceTile S G (G.target e) (G.target f),
          z = (G.translation e - G.translation f) + S.action y := by
  constructor
  · rintro ⟨p, q, rfl⟩
    refine ⟨p.edge 0, q.edge 0, p.source_zero, q.source_zero, ?_⟩
    refine ⟨realize S G p.tail.edge - realize S G q.tail.edge,
      ⟨p.tail, q.tail, rfl⟩, ?_⟩
    have hptail : (fun n => p.edge (n + 1)) = p.tail.edge := by
      funext n
      rfl
    have hqtail : (fun n => q.edge (n + 1)) = q.tail.edge := by
      funext n
      rfl
    rw [realize_eq_translation_add_action_tail S G p.edge,
      realize_eq_translation_add_action_tail S G q.edge, map_sub]
    rw [hptail, hqtail]
    abel
  · rintro ⟨e, f, he, hf, y, ⟨p, q, hpq⟩, hz⟩
    subst v
    subst w
    refine ⟨p.prepend e, q.prepend f, ?_⟩
    have hpe : (p.prepend e).edge 0 = e := by
      rfl
    have hpf : (q.prepend f).edge 0 = f := by
      rfl
    have hptail : (fun n => (p.prepend e).edge (n + 1)) = p.edge := by
      funext n
      rfl
    have hqtail : (fun n => (q.prepend f).edge (n + 1)) = q.edge := by
      funext n
      rfl
    rw [realize_eq_translation_add_action_tail S G (p.prepend e).edge,
      realize_eq_translation_add_action_tail S G (q.prepend f).edge,
      hpe, hpf, hptail, hqtail]
    calc
      G.translation e + S.action (realize S G p.edge) -
          (G.translation f + S.action (realize S G q.edge)) =
          (G.translation e - G.translation f) +
            S.action (realize S G p.edge - realize S G q.edge) := by
              rw [map_sub]
              abel
      _ = (G.translation e - G.translation f) + S.action y := by
            rw [hpq]
      _ = z := hz.symm

/-! ## Compactness from the finite path space

The next result supplies the compact-attractor leg rather than recording it
as a certificate flag.  A finite edge alphabet is compact in its discrete
topology; valid histories form a closed subset of the product path space;
the uniformly convergent realization series is continuous.
-/

theorem StableAction.continuous_iterate (S : StableAction E) (n : ℕ) :
    Continuous (S.iterate n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact S.action.continuous.comp ih

variable [Fintype Vertex] [TopologicalSpace Vertex] [DiscreteTopology Vertex]
  [TopologicalSpace Edge] [DiscreteTopology Edge]

def validAddressSet (G : EdgeSystem E Vertex Edge) (v : Vertex) : Set (ℕ → Edge) :=
  {edge : ℕ → Edge | G.source (edge 0) = v ∧
    ∀ n, G.target (edge n) = G.source (edge (n + 1))}

theorem isClosed_validAddressSet (G : EdgeSystem E Vertex Edge) (v : Vertex) :
    IsClosed (validAddressSet G v) := by
  have hsource : Continuous (fun edge : ℕ → Edge => G.source (edge 0)) :=
    continuous_of_discreteTopology.comp (continuous_apply 0)
  have htarget : ∀ n, Continuous (fun edge : ℕ → Edge => G.target (edge n)) :=
    fun n => continuous_of_discreteTopology.comp (continuous_apply n)
  have hnext : ∀ n, Continuous (fun edge : ℕ → Edge => G.source (edge (n + 1))) :=
    fun n => continuous_of_discreteTopology.comp (continuous_apply (n + 1))
  rw [validAddressSet, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_eq hsource continuous_const).inter
    (isClosed_iInter fun n => isClosed_eq (htarget n) (hnext n))

theorem continuous_realize (S : StableAction E) (G : EdgeSystem E Vertex Edge) :
    Continuous (realize S G : (ℕ → Edge) → E) := by
  unfold realize
  apply continuous_tsum
  · intro n
    exact (S.continuous_iterate n).comp
      (continuous_of_discreteTopology.comp (continuous_apply n))
  · exact (summable_geometric_of_lt_one S.ratio_nonneg S.ratio_lt_one).mul_right
      G.translationBound
  · intro n edge
    exact norm_addressTerm_le S G edge n

def rawTile (S : StableAction E) (G : EdgeSystem E Vertex Edge) (v : Vertex) : Set E :=
  realize S G '' validAddressSet G v

theorem rawTile_eq_tile (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (v : Vertex) : rawTile S G v = tile S G v := by
  ext x
  constructor
  · rintro ⟨edge, ⟨hzero, hcompat⟩, rfl⟩
    exact ⟨⟨edge, hzero, hcompat⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.edge, ⟨p.source_zero, p.compatible⟩, rfl⟩

theorem isCompact_tile (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (v : Vertex) : IsCompact (tile S G v) := by
  rw [← rawTile_eq_tile S G v]
  exact (isClosed_validAddressSet G v).isCompact.image (continuous_realize S G)

/-- The difference attractor is the continuous image of the product of its
two endpoint tiles.  This makes compactness a consequence of the ordinary
address compactness, with no separation or preferred shell geometry. -/
theorem differenceTile_eq_sub_image (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v w : Vertex) :
    differenceTile S G v w =
      (fun p : E × E => p.1 - p.2) '' (tile S G v ×ˢ tile S G w) := by
  ext z
  constructor
  · rintro ⟨p, q, hpq⟩
    exact ⟨(realize S G p.edge, realize S G q.edge),
      ⟨⟨p, rfl⟩, ⟨q, rfl⟩⟩, hpq⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨p, hp⟩, ⟨q, hq⟩⟩, hz⟩
    refine ⟨p, q, ?_⟩
    rw [hp, hq]
    exact hz

/-- Compactness of the exact contact/difference attractor. -/
theorem isCompact_differenceTile (S : StableAction E)
    (G : EdgeSystem E Vertex Edge) (v w : Vertex) :
    IsCompact (differenceTile S G v w) := by
  rw [differenceTile_eq_sub_image S G v w]
  exact (isCompact_tile S G v).prod (isCompact_tile S G w) |>.image
    (continuous_fst.sub continuous_snd)

/-! ## Quotient surjectivity gives translation covering

CSY's torus and the non-unit solenoidal carrier have the same abstract
geometry here: a continuous additive projection whose kernel is the actual
translation lattice.  Once the compact realized tile has dense quotient
image, compactness upgrades density to surjectivity, and kernel exactness
turns surjectivity into a literal lattice-translate covering of the entire
representation space.
-/

/-- Union of the finitely many graph-directed tiles. -/
def totalTile (S : StableAction E) (G : EdgeSystem E Vertex Edge) : Set E :=
  ⋃ v : Vertex, tile S G v

theorem isCompact_totalTile (S : StableAction E) (G : EdgeSystem E Vertex Edge) :
    IsCompact (totalTile S G) := by
  unfold totalTile
  exact isCompact_iUnion fun v => isCompact_tile S G v

/-! ## Open-set form of the density obligation

For adelic promotion, the useful source-side statement is often an
approximation theorem for every nonempty open neighborhood rather than a
bare `DenseRange` proposition.  This bridge keeps that witness shape
explicit and kernel-checkable. -/

/-- Every nonempty open target set is hit by `f`. -/
def OpenSetHit {X Y : Type*} [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → U.Nonempty → ∃ x : X, f x ∈ U

/-- An open-set approximation witness implies dense range. -/
theorem denseRange_of_openSetHit
    {X Y : Type*} [TopologicalSpace Y] (f : X → Y)
    (hhit : OpenSetHit f) : DenseRange f := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU hUnempty
  obtain ⟨x, hx⟩ := hhit U hU hUnempty
  exact ⟨f x, hx, ⟨x, rfl⟩⟩

/-- Dense range supplies the same open-set approximation witness in the
direction used by Mathlib's weak-approximation theorems. -/
theorem openSetHit_of_denseRange
    {X Y : Type*} [TopologicalSpace Y] (f : X → Y)
    (hdense : DenseRange f) : OpenSetHit f := by
  intro U hU hUnempty
  exact hdense.exists_mem_open hU hUnempty

theorem openSetHit_of_surjective_continuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hsurjective : Function.Surjective f)
    (_hcontinuous : Continuous f) :
    OpenSetHit f := by
  intro U hU hUnempty
  obtain ⟨y, hyU⟩ := hUnempty
  obtain ⟨x, hxf⟩ := hsurjective y
  exact ⟨x, hxf ▸ hyU⟩

/-- Open-set approximation composes with a dense source parametrization.
This is the form needed when weak approximation is proved first for a
number-field embedding, while the concrete prefix system supplies only a
dense map into that number field. -/
theorem openSetHit_comp_of_denseRange
    {X Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (s : X → Y) (f : Y → Z) (hs : DenseRange s)
    (hf : OpenSetHit f) (hfc : Continuous f) :
    OpenSetHit (f ∘ s) := by
  intro U hU hUnempty
  obtain ⟨y, hy⟩ := hf U hU hUnempty
  obtain ⟨x, hx⟩ := hs.exists_mem_open (hU.preimage hfc) ⟨y, hy⟩
  exact ⟨x, hx⟩

/-- A source-exact quotient carrier.  The kernel identity is the algebraic
content needed to recover lattice translations from equality in the quotient;
neither quotient surjectivity nor covering is stored in this structure. -/
structure RepresentationQuotient (E Q : Type*)
    [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup Q] [TopologicalSpace Q] where
  lattice : AddSubgroup E
  projection : E →ₜ+ Q
  kernel_eq_lattice : projection.toAddMonoidHom.ker = lattice

variable {Q : Type*} [AddCommGroup Q] [TopologicalSpace Q]

/-- Literal covering by translates of one realized set. -/
def TranslationCover (L : AddSubgroup E) (T : Set E) : Prop :=
  ∀ x : E, ∃ y ∈ T, ∃ l ∈ L, x = y + l

/-- Surjectivity of a quotient map on `T` constructively produces the
translation covering. -/
theorem translationCover_of_surjective_restriction
    (R : RepresentationQuotient E Q) (T : Set E)
    (hsurj : Function.Surjective
      (fun y : T => R.projection y.1)) :
    TranslationCover R.lattice T := by
  intro x
  obtain ⟨y, hy⟩ := hsurj (R.projection x)
  have hker : x - y.1 ∈ R.projection.toAddMonoidHom.ker := by
    change R.projection (x - y.1) = 0
    rw [map_sub, hy.symm, sub_self]
  have hlattice : x - y.1 ∈ R.lattice := by
    rw [← R.kernel_eq_lattice]
    exact hker
  exact ⟨y.1, y.2, x - y.1, hlattice, by abel⟩

/-- A continuous map from a compact space into a Hausdorff space is onto as
soon as its range is dense.  This is the compactness step used in CSY's
torus epimorphism and in the completed-solenoid analogue. -/
theorem surjective_of_compact_denseRange
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hdense : DenseRange f) :
    Function.Surjective f := by
  rw [← Set.range_eq_univ]
  have hcompact : IsCompact (Set.range f) := by
    simpa only [Set.image_univ] using isCompact_univ.image hf
  have hclosed : IsClosed (Set.range f) := hcompact.isClosed
  calc
    Set.range f = closure (Set.range f) := hclosed.closure_eq.symm
    _ = Set.univ := hdense.closure_eq

/-- A dense orbit remains dense after replacing each orbit point by a realized
representative.  This is the constructive density interface for a geometric
realization: the substitution theorem is split into dense source orbit and
pointwise history realization. -/
theorem denseRange_of_dense_orbit_with_representatives
    {I H X : Type*} [TopologicalSpace X]
    (orbit : I → X) (realized : H → X)
    (hdense : DenseRange orbit)
    (hrepresented : ∀ i, ∃ h, realized h = orbit i) :
    DenseRange realized := by
  apply Dense.mono (s₁ := Set.range orbit) (s₂ := Set.range realized) ?_ hdense
  rintro x ⟨i, rfl⟩
  rcases hrepresented i with ⟨h, hh⟩
  exact ⟨h, hh⟩

/-- Dense image of the compact graph-directed tile in an exact quotient
forces a genuine lattice-translate covering of the full representation
space.  No caller-supplied covering flag remains. -/
theorem translationCover_of_dense_realized_quotient
    [T2Space Q]
    (S : StableAction E) (G : EdgeSystem E Vertex Edge)
    (R : RepresentationQuotient E Q)
    (hdense : DenseRange
      (fun y : totalTile S G => R.projection y.1)) :
    TranslationCover R.lattice (totalTile S G) := by
  letI : CompactSpace (totalTile S G) :=
    isCompact_iff_compactSpace.mp (isCompact_totalTile S G)
  apply translationCover_of_surjective_restriction R (totalTile S G)
  exact surjective_of_compact_denseRange _
    (R.projection.continuous.comp continuous_subtype_val) hdense

end StableAffineRealization
end Foundations.Substitutions.Geometry
