import Foundations.Substitutions.Geometry.ExactAddressMeasure

/-!
# Determinized contact-address events

A frontier is a SET of compatible minus contacts. A single incoming plus
occurrence updates the whole set; every compatible minus occurrence is kept.
Its event is a UNION, so several minus addresses are not counted as several
copies of the same overlap. All statements use the completed carrier's Haar
measure; no geometric approximants or multiplicity-one assumptions occur.
-/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

def frontierEvent (b : B) (F : Finset (Q × B)) : Set T :=
  ⋃ v ∈ F, S.contact v.1 b v.2

noncomputable def nextContactFrontier (e : E) (F : Finset (Q × B)) : Finset (Q × B) := by
  classical
  exact F.biUnion fun v =>
    (Finset.univ.filter (fun j : E => S.letter j = v.2)).image fun j =>
      ((S.nbTarget v.1 e j).1, S.parent j)

theorem nextContactFrontier_mem (e : E) (F : Finset (Q × B)) (v' : Q × B) :
    v' ∈ S.nextContactFrontier e F ↔
      ∃ v ∈ F, ∃ j : E, S.letter j = v.2 ∧ v' = ((S.nbTarget v.1 e j).1, S.parent j) := by
  classical
  simp only [nextContactFrontier, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, j, hj, heq⟩
    exact ⟨v, hv, j, hj, heq.symm⟩
  · rintro ⟨v, hv, j, hj, heq⟩
    exact ⟨v, hv, j, hj, heq.symm⟩

theorem frontierEvent_closed (b : B) (F : Finset (Q × B)) : IsClosed (S.frontierEvent b F) :=
  F.finite_toSet.isClosed_biUnion (fun v _ => S.contact_isClosed v.1 b v.2)

theorem frontierEvent_subset (b : B) (F : Finset (Q × B)) :
    S.frontierEvent b F ⊆ S.tile b := by
  intro x hx
  obtain ⟨v, _, hv⟩ := Set.mem_iUnion₂.mp hx
  exact hv.1

theorem frontierEvent_empty (b : B) : S.frontierEvent b ∅ = ∅ := by
  simp [frontierEvent]

theorem frontierEvent_eq_tile_of_diagonal (b : B) (F : Finset (Q × B))
    (diagonal : ((0 : Q), b) ∈ F) : S.frontierEvent b F = S.tile b := by
  apply Set.Subset.antisymm (S.frontierEvent_subset b F)
  intro x hx
  apply Set.mem_iUnion₂.mpr
  refine ⟨(0,b), diagonal, hx, ?_⟩
  simpa [contact] using hx

theorem nextContactFrontier_contains_diagonal (b : B) (e : E)
    (valid : S.letter e = b) (F : Finset (Q × B)) (diagonal : ((0 : Q),b) ∈ F) :
    ((0 : Q), S.parent e) ∈ S.nextContactFrontier e F := by
  rw [S.nextContactFrontier_mem]
  refine ⟨(0,b), diagonal, e, valid, ?_⟩
  simp [nbTarget]

theorem nextFrontier_subset_pull (b : B) (e : E) (he : S.letter e = b)
    (F : Finset (Q × B)) :
    S.frontierEvent (S.parent e) (S.nextContactFrontier e F) ⊆
      S.addressPull e (S.frontierEvent b F) := by
  classical
  intro y hy
  obtain ⟨v', hv', hyv'⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨v, hv, himage⟩ := Finset.mem_biUnion.mp hv'
  obtain ⟨j, hfilter, rfl⟩ := Finset.mem_image.mp himage
  have hjl := (Finset.mem_filter.mp hfilter).2
  have hx := S.contactBranch_subset_contact v.1 b v.2 (e,j) he hjl ⟨y, hyv', rfl⟩
  exact ⟨hyv'.1, Set.mem_iUnion₂.mpr ⟨v, hv, hx⟩⟩

/-- The exact preimage event and the updated frontier differ only at the
finite source base points in the tile equations. Those are Haar-null. -/
theorem addressPull_frontier_ae (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (e : E) (he : S.letter e = b) (F : Finset (Q × B)) :
    S.addressPull e (S.frontierEvent b F) =ᵐ[μ]
      S.frontierEvent (S.parent e) (S.nextContactFrontier e F) := by
  classical
  haveI := S.nhdsNe_neBot
  choose z0 hz0 using S.tile_sub
  let N : Set T := ⋃ v ∈ F, {S.Φ.symm (z0 v.2 + S.γ v.1 - S.γ (S.dq e))}
  have hN : μ N = 0 :=
    (measure_biUnion_null_iff F.countable_toSet).2 (fun _ _ => measure_singleton _)
  have hs : S.addressPull e (S.frontierEvent b F) ⊆
      N ∪ S.frontierEvent (S.parent e) (S.nextContactFrontier e F) := by
    intro y hy
    obtain ⟨v, hv, hvy⟩ := Set.mem_iUnion₂.mp hy.2
    rcases hz0 v.2 hvy.2 with hp | hj
    · left
      refine Set.mem_iUnion₂.mpr ⟨v, hv, ?_⟩
      apply S.Φ.injective
      rw [S.Φ.apply_symm_apply]
      change S.Φ y = z0 v.2 + S.γ v.1 - S.γ (S.dq e)
      calc
        S.Φ y = (S.γ (S.dq e)+S.Φ y-S.γ v.1)+S.γ v.1-S.γ (S.dq e) := by abel
        _ = _ := by rw [show S.γ (S.dq e)+S.Φ y-S.γ v.1 = z0 v.2 from hp]
    · right
      obtain ⟨j, hj, w, hw, hxw⟩ := Set.mem_iUnion₂.mp hj
      have hjl : S.letter j = v.2 := (Finset.mem_filter.mp hj).2
      have ht : S.Φ (S.γ (S.nbTarget v.1 e j).1) =
          S.γ v.1 + S.γ (S.dq j)-S.γ (S.dq e) := by
        rw [← S.A_γ]
        simp only [nbTarget, S.A.apply_symm_apply, map_sub, map_add]
      have heq : y-S.γ (S.nbTarget v.1 e j).1 = w := by
        apply S.Φ.injective
        rw [map_sub, ht]
        calc
          S.Φ y - (S.γ v.1+S.γ (S.dq j)-S.γ (S.dq e)) =
              (S.γ (S.dq e)+S.Φ y-S.γ v.1)-S.γ (S.dq j) := by abel
          _ = S.Φ w := by
            rw [← show S.γ (S.dq j)+S.Φ w = S.γ (S.dq e)+S.Φ y-S.γ v.1 from hxw]
            abel
      apply Set.mem_iUnion₂.mpr
      refine ⟨((S.nbTarget v.1 e j).1, S.parent j), ?_, hy.1, ?_⟩
      · apply Finset.mem_biUnion.mpr
        refine ⟨v, hv, Finset.mem_image.mpr ⟨j, ?_, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl⟩
      · change y-S.γ (S.nbTarget v.1 e j).1 ∈ S.tile (S.parent j)
        rw [heq]
        exact hw
  have hnot : ∀ᵐ y ∂μ, y ∉ N := (measure_eq_zero_iff_ae_notMem).mp hN
  filter_upwards [hnot] with y hy
  apply propext
  constructor
  · intro hp
    exact (hs hp).resolve_left hy
  · intro hp
    exact S.nextFrontier_subset_pull b e he F hp

theorem measure_addressPull_frontier (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (e : E) (he : S.letter e = b) (F : Finset (Q × B)) :
    μ (S.addressPull e (S.frontierEvent b F)) =
      μ (S.frontierEvent (S.parent e) (S.nextContactFrontier e F)) :=
  measure_congr (S.addressPull_frontier_ae μ b e he F)

/-- Exact deterministic-frontier mass equation: ONE plus edge is shared
by every candidate minus history, whose events are unioned before measuring. -/
theorem measure_frontier_refinement (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (F : Finset (Q × B)) :
    μ (S.frontierEvent b F) =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ENNReal.ofReal S.lam⁻¹ *
          μ (S.frontierEvent (S.parent e) (S.nextContactFrontier e F)) := by
  rw [S.measure_event_refinement μ b _ (S.frontierEvent_closed b F).measurableSet
    (S.frontierEvent_subset b F)]
  apply Finset.sum_congr rfl
  intro e he
  rw [S.measure_addressPull_frontier μ b e (Finset.mem_filter.mp he).2 F]

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
