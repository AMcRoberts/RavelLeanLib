import Mathlib

namespace Foundations.OverlapMeasure

open MeasureTheory TopologicalSpace

theorem interiors_disjoint_of_measure_inter_zero
    {V : Type*} [MeasurableSpace V] [TopologicalSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) [μ.IsOpenPosMeasure]
    {s t : Set V} (h : μ (s ∩ t) = 0) :
    Disjoint (interior s) (interior t) := by
  rw [Set.disjoint_left]
  intro x hxs hxt
  let u : Set V := interior s ∩ interior t
  have hu : u.Nonempty := ⟨x, hxs, hxt⟩
  have hu_open : IsOpen u := isOpen_interior.inter isOpen_interior
  have hu_sub : u ⊆ s ∩ t :=
    Set.inter_subset_inter interior_subset interior_subset
  have hzero : μ u = 0 := le_antisymm ((measure_mono hu_sub).trans_eq h) bot_le
  exact (hu_open.measure_ne_zero μ hu) hzero

theorem pairwise_interiors_disjoint_of_pairwise_measure_inter_zero
    {V : Type*} [MeasurableSpace V] [TopologicalSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) [μ.IsOpenPosMeasure]
    {ι : Type*} {K : ι → Set V}
    (h : Pairwise (fun i j => μ (K i ∩ K j) = 0)) :
    Pairwise (fun i j => Disjoint (interior (K i)) (interior (K j))) := by
  intro i j hij
  exact interiors_disjoint_of_measure_inter_zero μ (h hij)

end Foundations.OverlapMeasure
