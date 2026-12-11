import Foundations.Substitutions.Geometry.MultipleTiling

/-! # Overlap coincidence, tabled by merge time, gives multiplicity one

Two translated tiles of the covering family that overlap in interior are the dual of a balanced
pair of strands.  The parent map `pmap` sends a tile to its child at the inflated point and is
injective along the forward orbit of every good point (`pmap_injOn_cov`), so two distinct tiles
covering a good point never merge.  Hence: if every pair of distinct tiles with overlapping
interiors **merges** after finitely many parent steps, no good frontier-free point lies under two
tiles, and the covering degree is one.

Boundary contacts need not merge and are not asked to; a frontier-free point lies in the interior
of every tile covering it.  The hypothesis is carried as an explicit table of merge times (a rank
table), never as a bare proposition. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Filter Topology

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

namespace SelfReplicatingTiling

section merge
variable [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]

/-- Distinct tiles are never merged by the iterated parent map along a good orbit. -/
theorem pmap_iter_injOn_cov (z : T) (hz : z ∈ S.goodSet) (n : ℕ) :
    Set.InjOn (S.pmap^[n]) (S.cov z) := by
  have hgood : ∀ k, S.Φ^[k] z ∉ ⋃ i, S.badSet i := by
    intro k hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hb
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 hz k) i) hi
  have hinjIter : ∀ n k, Set.InjOn (S.pmap^[n]) (S.cov (S.Φ^[k] z)) := by
    intro n; induction n with
    | zero => intro k; exact Set.injOn_id _
    | succ n ih =>
      intro k
      rw [Function.iterate_succ]
      refine Set.InjOn.comp (ih (k + 1)) (S.pmap_injOn_cov _ (hgood k)) ?_
      intro p hp
      have := S.pmap_mem_cov _ p hp
      have e : S.Φ^[k + 1] z = S.Φ (S.Φ^[k] z) := Function.iterate_succ_apply' _ _ _
      show S.pmap p ∈ S.cov (S.Φ^[k + 1] z)
      rw [e]; exact this
  simpa using hinjIter n 0

/-- A frontier-free point of a tile lies in its interior. -/
theorem mem_interior_of_off {z : T} (hz : z ∈ S.Off) {p : Q × B} (hp : p ∈ S.cov z) :
    z ∈ interior (S.gamTile p) := by
  have hfr : z - S.γ p.1 ∉ frontier (S.tile p.2) := hz p hp.1
  have hint : z - S.γ p.1 ∈ interior (S.tile p.2) := by
    by_contra hni
    exact hfr ⟨subset_closure hp.2, hni⟩
  have hcont : Continuous (fun x : T => x - S.γ p.1) := continuous_id.sub continuous_const
  have hopen : IsOpen ((fun x : T => x - S.γ p.1) ⁻¹' interior (S.tile p.2)) :=
    isOpen_interior.preimage hcont
  have hsub : (fun x : T => x - S.γ p.1) ⁻¹' interior (S.tile p.2) ⊆ S.gamTile p :=
    fun x (hx : x - S.γ p.1 ∈ interior (S.tile p.2)) =>
      (interior_subset hx : x - S.γ p.1 ∈ S.tile p.2)
  exact (interior_maximal hsub hopen) hint

/-- **A table of merge times for overlapping tiles.**  For every pair of distinct tiles of the
covering family whose interiors overlap, a number of parent steps after which they coincide. -/
structure OverlapMergeTable where
  time : Q × B → Q × B → ℕ
  merges : ∀ p ∈ S.Gam, ∀ p' ∈ S.Gam, p ≠ p' →
    (interior (S.gamTile p) ∩ interior (S.gamTile p')).Nonempty →
      S.pmap^[time p p'] p = S.pmap^[time p p'] p'

/-- **Overlap coincidence gives a frontier-free point of degree one.** -/
theorem OverlapMergeTable.exists_off_degree_one (M : S.OverlapMergeTable) :
    ∃ z, z ∈ S.Off ∧ S.degree z = 1 := by
  obtain ⟨z, hzg, hzo⟩ := S.exists_good_off
  refine ⟨z, hzo, ?_⟩
  have hle : S.degree z ≤ 1 := by
    by_contra hlt
    push Not at hlt
    unfold degree at hlt
    obtain ⟨p1, hp1, p2, hp2, hne⟩ := (Set.one_lt_ncard (S.cov_finite z)).1 hlt
    have hov : (interior (S.gamTile p1) ∩ interior (S.gamTile p2)).Nonempty :=
      ⟨z, S.mem_interior_of_off hzo hp1, S.mem_interior_of_off hzo hp2⟩
    exact hne (S.pmap_iter_injOn_cov z hzg (M.time p1 p2) hp1 hp2 (M.merges p1 hp1.1 p2 hp2.1 hne hov))
  exact le_antisymm hle (S.one_le_degree z)

/-- **Multiplicity one from an overlap-coincidence table.** -/
theorem OverlapMergeTable.genericDegree_eq_one (M : S.OverlapMergeTable) :
    S.genericDegree = 1 := by
  obtain ⟨z, -, hz⟩ := M.exists_off_degree_one
  exact S.genericDegree_eq_one_iff.2 ⟨z, hz⟩

end merge

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.OverlapMergeTable.genericDegree_eq_one
