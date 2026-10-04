import Mathlib
import Foundations.RauzyTiling

/-!
# Off-boundary points of a locally finite closed tiling are dense
-/

namespace Foundations.Substitutions.Geometry

open Foundations.RauzyTiling Topology

variable {E A : Type*} [NormedAddCommGroup E] [ProperSpace E]

theorem translatedTile_eq_image (tile : Set E) (t : E) :
    translatedTile tile t = (fun x => x + t) '' tile := by
  ext z
  simp only [translatedTile, translateSet, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem translatedTile_isClosed (tile : Set E) (h : IsClosed tile) (t : E) :
    IsClosed (translatedTile tile t) := by
  rw [translatedTile_eq_image]
  exact (Homeomorph.addRight t).isClosedEmbedding.isClosed_iff_image_isClosed.1 h

/-- Every nonempty open set contains a point lying on no frontier of a translated tile. -/
theorem exists_offBoundary_in_open (pieces : A → Set E) (hclosed : ∀ a, IsClosed (pieces a))
    (translations : Set (E × A))
    (hlf : ∀ K : Set E, IsCompact K →
      Set.Finite {q ∈ translations | (translatedTile (pieces q.2) q.1 ∩ K).Nonempty})
    (U : Set E) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z ∈ U, z ∈ offBoundary pieces translations := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  set F := {q ∈ translations | (translatedTile (pieces q.2) q.1 ∩ Metric.closedBall x (r / 2)).Nonempty}
    with hF
  have hFfin : F.Finite := hlf _ (isCompact_closedBall x (r / 2))
  set V : Set E := ⋃ q ∈ F, frontier (translatedTile (pieces q.2) q.1) with hV
  have hVclosed : IsClosed V := by
    refine hFfin.isClosed_biUnion fun q _ => isClosed_frontier
  have hVint : interior V = ∅ := by
    have : ∀ s : Finset (E × A), (∀ q ∈ s, q ∈ F) →
        interior (⋃ q ∈ s, frontier (translatedTile (pieces q.2) q.1)) = ∅ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.set_biUnion_insert]
        have h2 : interior (frontier (translatedTile (pieces a.2) a.1)) = ∅ :=
          interior_frontier (translatedTile_isClosed _ (hclosed _) _)
        have h3 : IsClosed (⋃ q ∈ s, frontier (translatedTile (pieces q.2) q.1)) :=
          (s.finite_toSet.isClosed_biUnion fun q _ => isClosed_frontier)
        rw [Set.union_comm, interior_union_isClosed_of_interior_empty h3 h2]
        exact ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    have := this hFfin.toFinset (fun q hq => hFfin.mem_toFinset.1 hq)
    simpa [hV] using this
  -- a point of the small ball outside `V`
  have hball : (Metric.ball x (r / 2)).Nonempty := ⟨x, Metric.mem_ball_self (by positivity)⟩
  have hnot : ¬ Metric.ball x (r / 2) ⊆ V := by
    intro hsub
    have : Metric.ball x (r / 2) ⊆ interior V := interior_maximal hsub Metric.isOpen_ball
    rw [hVint] at this
    exact Set.eq_empty_iff_forall_notMem.1 (Set.subset_empty_iff.1 this) x
      (Metric.mem_ball_self (by positivity)) |>.elim
  obtain ⟨z, hzB, hzV⟩ := Set.not_subset.1 hnot
  refine ⟨z, hrU (by
    have : dist z x < r / 2 := hzB
    show dist z x < r
    linarith), ?_⟩
  intro q hq hfront
  by_cases hqF : q ∈ F
  · exact hzV (Set.mem_biUnion hqF hfront)
  · have hnot2 : (translatedTile (pieces q.2) q.1 ∩ Metric.closedBall x (r / 2)) = ∅ := by
      by_contra hne'
      exact hqF ⟨hq, Set.nonempty_iff_ne_empty.2 hne'⟩
    have hz1 : z ∈ Metric.closedBall x (r / 2) := Metric.ball_subset_closedBall hzB
    have hz2 : z ∈ translatedTile (pieces q.2) q.1 := by
      have := hfront.1
      rwa [(translatedTile_isClosed _ (hclosed _) _).closure_eq] at this
    exact (Set.eq_empty_iff_forall_notMem.1 hnot2) z ⟨hz2, hz1⟩

end Foundations.Substitutions.Geometry
