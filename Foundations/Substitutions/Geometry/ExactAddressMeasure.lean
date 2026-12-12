import Foundations.Substitutions.Geometry.ExactContactMeasure

/-!
# Haar refinement of arbitrary measurable source events

One incoming plus occurrence is selected for the WHOLE event. Preimages keep
all compatible minus alternatives as sets; overlapping alternatives are not
added as if they were disjoint.
-/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

def addressAffine (e : E) (y : T) : T := S.γ (S.dq e) + S.Φ y

def addressPull (e : E) (U : Set T) : Set T :=
  {y | y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ U}

theorem addressPull_measurable (e : E) {U : Set T} (hU : MeasurableSet U) :
    MeasurableSet (S.addressPull e U) :=
  (S.tile_compact _).isClosed.measurableSet.inter
    (hU.preimage (continuous_const.add S.Φ_cont).measurable)

theorem addressPull_image (e : E) (U : Set T) :
    S.addressAffine e '' S.addressPull e U = U ∩ S.branch e := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hu⟩, rfl⟩
    exact ⟨hu, y, hy, rfl⟩
  · rintro ⟨hu, y, hy, rfl⟩
    exact ⟨y, ⟨hy, hu⟩, rfl⟩

theorem addressAffine_measure (μ : Measure T) [μ.IsAddHaarMeasure]
    (e : E) (U : Set T) (hU : MeasurableSet U) :
    μ (S.addressAffine e '' U) = ENNReal.ofReal S.lam⁻¹ * μ U := by
  have he : S.addressAffine e '' U =
      (fun z => S.γ (S.dq e)+z) '' (S.Φ '' U) := by rw [Set.image_image]; rfl
  rw [he, Set.image_add_left, measure_preimage_add, S.haar_image_exact μ U hU]

/-- Complete branch refinement for ANY measurable event inside a source
tile, not merely pair intersections. No tiling or multiplicity-one premise. -/
theorem measure_event_refinement (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (U : Set T) (hU : MeasurableSet U) (hsub : U ⊆ S.tile b) :
    μ U = ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
      ENNReal.ofReal S.lam⁻¹ * μ (S.addressPull e U) := by
  classical
  let I := Finset.univ.filter (fun e : E => S.letter e = b)
  let V := ⋃ e ∈ I, U ∩ S.branch e
  have hd : Set.Pairwise (↑I : Set E)
      (fun e f => AEDisjoint μ (U ∩ S.branch e) (U ∩ S.branch f)) := by
    intro e he f hf hne
    apply measure_mono_null (t := S.branch e ∩ S.branch f)
    · intro x hx
      exact ⟨hx.1.2, hx.2.2⟩
    · exact S.branch_inter_null_haar μ e f hne
        ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
  have hm : μ V = ∑ e ∈ I, μ (U ∩ S.branch e) :=
    measure_biUnion_finset₀ hd (fun e _ =>
      (hU.inter (S.branch_compact e).isClosed.measurableSet).nullMeasurableSet)
  have hv : μ U = μ V := by
    apply le_antisymm
    · haveI := S.nhdsNe_neBot
      obtain ⟨z0, hz0⟩ := S.tile_sub b
      have hc : U ⊆ {z0} ∪ V := by
        intro x hx
        rcases hz0 (hsub hx) with h | h
        · exact Or.inl h
        · right
          obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp h
          exact Set.mem_iUnion₂.mpr ⟨e, he, hx, hxe⟩
      exact (measure_mono hc).trans (by simpa using measure_union_le ({z0} : Set T) V (μ := μ))
    · exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  rw [hv, hm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← S.addressPull_image e U, S.addressAffine_measure μ e _ (S.addressPull_measurable e hU)]

theorem measure_tile_refinement (μ : Measure T) [μ.IsAddHaarMeasure] (b : B) :
    μ (S.tile b) = ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
      ENNReal.ofReal S.lam⁻¹ * μ (S.tile (S.parent e)) := by
  rw [S.measure_event_refinement μ b (S.tile b) (S.tile_compact b).isClosed.measurableSet Set.Subset.rfl]
  apply Finset.sum_congr rfl
  intro e he
  have hl : S.letter e = b := (Finset.mem_filter.mp he).2
  have hp : S.addressPull e (S.tile b) = S.tile (S.parent e) := by
    ext y
    constructor
    · exact fun h => h.1
    · intro hy
      refine ⟨hy, ?_⟩
      rw [← hl]
      exact S.branch_sub e ⟨y, hy, rfl⟩
  rw [hp]

/-- Haar-conditioned probability of one ORIGINAL incoming occurrence. -/
noncomputable def addressProbability (μ : Measure T) (e : E) : ℝ≥0∞ :=
  (ENNReal.ofReal S.lam⁻¹ * μ (S.tile (S.parent e))) / μ (S.tile (S.letter e))

theorem addressProbability_sum (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (positive : 0 < μ (S.tile b)) :
    (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b), S.addressProbability μ e) = 1 := by
  have he : (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b), S.addressProbability μ e) =
      (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ENNReal.ofReal S.lam⁻¹ * μ (S.tile (S.parent e))) / μ (S.tile b) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    unfold addressProbability
    rw [(Finset.mem_filter.mp he).2]
    rfl
  rw [he, ← S.measure_tile_refinement μ b]
  exact ENNReal.div_self positive.ne' (S.tile_compact b).measure_lt_top.ne

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
