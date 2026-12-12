import Foundations.Substitutions.NeighborSearch

/-!
# The project's list-based drift check as a grouped sum

`outSum edges Z u v` sums, over all guarded edge pairs from `v`, the weight of the target if the
target is in `Z`.  For a duplicate-free list `Z` this equals `Σ_{z ∈ Z} (# edge pairs v → z) · u z`,
so a weight *function* satisfying the graph inequality gives `driftOK`.
-/

namespace Foundations.Substitutions

variable {rel : List ℤ} {N : ℕ}

/-- Number of edge pairs `v → v'`. -/
def NcntE (edges : List (NEdge rel N)) (v v' : NVert rel N) : ℕ :=
  ((nTargets edges v).map fun t => if t = v' then 1 else 0).sum

theorem sum_flatMap_gen {α β M : Type*} [AddCommMonoid M] (L : List α) (g : α → List β) (h : β → M) :
    ((L.flatMap g).map h).sum = (L.map fun b => ((g b).map h).sum).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_filterMap_gen {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → Option β) (F : β → M) :
    ((l.filterMap g).map F).sum = (l.map fun x => match g x with | some t => F t | none => 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hg : g x with
    | none => simp [List.filterMap_cons, hg, ih]
    | some y => simp [List.filterMap_cons, hg, ih]

/-- `outSum` as a sum over the targets. -/
theorem outSum_eq_targets (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (u : List ℚ)
    (v : NVert rel N) :
    outSum edges Z u v = ((nTargets edges v).map fun t =>
      if Z.contains t then u.getD (Z.idxOf t) 0 else 0).sum := by
  unfold outSum nTargets
  rw [sum_flatMap_gen]
  congr 1
  apply List.map_congr_left
  intro e _
  rw [sum_filterMap_gen]
  congr 1
  apply List.map_congr_left
  intro e' _
  by_cases hg : edgeGuard v e e' = true
  · simp [hg, matVert_eq]
  · simp [hg]

theorem sum_ite_eq_list {α : Type*} [DecidableEq α] (Z : List α) (hnd : Z.Nodup) (t : α) (g : α → ℚ) :
    (Z.map fun z => (if t = z then (1 : ℚ) else 0) * g z).sum = if t ∈ Z then g t else 0 := by
  induction Z with
  | nil => simp
  | cons z Z ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, ih hnd.2]
    by_cases htz : t = z
    · subst htz
      have : t ∉ Z := hnd.1
      simp [this]
    · by_cases ht : t ∈ Z
      · simp [htz, ht]
      · have : t ∉ z :: Z := by simp [htz, ht]
        simp [htz, ht, this]

/-- Grouping a sum over a list of targets by the value of the target. -/
theorem group_targets {α : Type*} [DecidableEq α] (Z : List α) (hnd : Z.Nodup) (g : α → ℚ) :
    ∀ L : List α, (L.map fun t => if t ∈ Z then g t else 0).sum =
      (Z.map fun z => ((L.map fun t => if t = z then 1 else 0).sum : ℕ) * g z).sum := by
  intro L
  induction L with
  | nil => simp
  | cons t L ih =>
    have h1 : (Z.map fun z => ((((t :: L).map fun t' => if t' = z then 1 else 0).sum : ℕ) : ℚ) * g z).sum =
        (Z.map fun z => (if t = z then (1 : ℚ) else 0) * g z).sum +
          (Z.map fun z => (((L.map fun t' => if t' = z then 1 else 0).sum : ℕ) : ℚ) * g z).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro z _
      by_cases htz : t = z
      · subst htz; simp [add_mul, add_comm]
      · simp [htz]
    rw [h1, sum_ite_eq_list Z hnd, List.map_cons, List.sum_cons, ih]

theorem zip_map_self {α β : Type*} (f : α → β) (Z : List α) : Z.zip (Z.map f) = Z.map fun z => (z, f z) := by
  induction Z with
  | nil => simp
  | cons z Z ih => simp [ih]

theorem getD_idxOf_map {α : Type*} [DecidableEq α] (u' : α → ℚ) (Z : List α) (t : α) (ht : t ∈ Z) :
    (Z.map u').getD (Z.idxOf t) 0 = u' t := by
  induction Z with
  | nil => simp at ht
  | cons z Z ih =>
    by_cases htz : t = z
    · subst htz; simp
    · have : t ∈ Z := by simpa [htz] using ht
      have hidx : (z :: Z).idxOf t = Z.idxOf t + 1 := by simp [List.idxOf_cons, htz, Ne.symm htz]
      rw [hidx, List.map_cons, List.getD_cons_succ]
      exact ih this

/-- **A weight function satisfying the graph inequality gives the project's `driftOK`.** -/
theorem driftOK_of_weights (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (hnd : Z.Nodup)
    (s : ℚ) (u' : NVert rel N → ℚ) (hpos : ∀ z ∈ Z, 0 < u' z)
    (hdr : ∀ v ∈ Z, (Z.map fun z => (NcntE edges v z : ℚ) * u' z).sum ≤ s * u' v) :
    driftOK edges Z (Z.map u') s = true := by
  unfold driftOK
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, zip_map_self]
  refine ⟨by simp, ?_⟩
  intro vu hvu
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hvu
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨hpos v hv, ?_⟩
  have hout : outSum edges Z (Z.map u') v = (Z.map fun z => (NcntE edges v z : ℚ) * u' z).sum := by
    rw [outSum_eq_targets]
    have h1 : ((nTargets edges v).map fun t =>
        if Z.contains t then (Z.map u').getD (Z.idxOf t) 0 else 0) =
        ((nTargets edges v).map fun t => if t ∈ Z then u' t else 0) := by
      apply List.map_congr_left
      intro t _
      by_cases htZ : t ∈ Z
      · simp [htZ, getD_idxOf_map u' Z t htZ]
      · simp [htZ]
    rw [h1]
    convert group_targets Z hnd u' (nTargets edges v) using 2
    · apply List.map_congr_left
      intro t _
      by_cases h : t ∈ Z <;> simp [h]
    · rfl
  rw [hout]
  exact hdr v hv

end Foundations.Substitutions

#print axioms Foundations.Substitutions.driftOK_of_weights
