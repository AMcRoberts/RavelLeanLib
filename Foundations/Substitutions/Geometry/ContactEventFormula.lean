import Foundations.Substitutions.Geometry.ContactAddressFrontier

/-! Exact finite Boolean contact events. Multiple competitors are expressed
by Boolean combinations of tagged contact frontiers; paths themselves are not
counted as additional covering tiles. One plus occurrence updates ALL atoms. -/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal

inductive ContactEventFormula (Q B : Type*) where
  | empty
  | whole
  | contact (frontier : Finset (Q × B))
  | conj (left right : ContactEventFormula Q B)
  | disj (left right : ContactEventFormula Q B)
  | neg (arg : ContactEventFormula Q B)

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

def formulaEvent (S : SelfReplicatingTiling T B E Q) (b : B) : ContactEventFormula Q B → Set T
  | .empty => ∅
  | .whole => S.tile b
  | .contact F => S.frontierEvent b F
  | .conj P R => formulaEvent S b P ∩ formulaEvent S b R
  | .disj P R => formulaEvent S b P ∪ formulaEvent S b R
  | .neg P => S.tile b \ formulaEvent S b P

noncomputable def formulaStep (S : SelfReplicatingTiling T B E Q) (e : E) : ContactEventFormula Q B → ContactEventFormula Q B
  | .empty => .empty
  | .whole => .whole
  | .contact F => .contact (S.nextContactFrontier e F)
  | .conj P R => .conj (formulaStep S e P) (formulaStep S e R)
  | .disj P R => .disj (formulaStep S e P) (formulaStep S e R)
  | .neg P => .neg (formulaStep S e P)

theorem formulaEvent_measurable (b : B) (P : ContactEventFormula Q B) :
    MeasurableSet (S.formulaEvent b P) := by
  induction P with
  | empty => exact MeasurableSet.empty
  | whole => exact (S.tile_compact b).isClosed.measurableSet
  | contact F => exact (S.frontierEvent_closed b F).measurableSet
  | conj P R hp hr => exact hp.inter hr
  | disj P R hp hr => exact hp.union hr
  | neg P hp => exact (S.tile_compact b).isClosed.measurableSet.diff hp

theorem formulaEvent_subset (b : B) (P : ContactEventFormula Q B) :
    S.formulaEvent b P ⊆ S.tile b := by
  induction P with
  | empty => exact Set.empty_subset _
  | whole => exact Set.Subset.rfl
  | contact F => exact S.frontierEvent_subset b F
  | conj P R hp hr => exact Set.inter_subset_left.trans hp
  | disj P R hp hr => exact Set.union_subset hp hr
  | neg P hp => exact Set.sdiff_subset

/-- All finite Boolean combinations share the SAME incoming plus edge.
The equality is of measurable events a.e., not merely a guessed mass identity. -/
theorem addressPull_formula_ae (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (e : E) (he : S.letter e = b) (P : ContactEventFormula Q B) :
    S.addressPull e (S.formulaEvent b P) =ᵐ[μ]
      S.formulaEvent (S.parent e) (S.formulaStep e P) := by
  have htile (y : T) (hy : y ∈ S.tile (S.parent e)) : S.addressAffine e y ∈ S.tile b := by
    rw [← he]
    exact S.branch_sub e ⟨y, hy, rfl⟩
  induction P with
  | empty =>
    exact Filter.Eventually.of_forall (fun y => propext (by simp [addressPull, formulaEvent, formulaStep]))
  | whole =>
    apply Filter.Eventually.of_forall
    intro y
    apply propext
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.tile b) ↔ y ∈ S.tile (S.parent e)
    exact ⟨fun h => h.1, fun h => ⟨h, htile y h⟩⟩
  | contact F => exact S.addressPull_frontier_ae μ b e he F
  | conj P R hp hr =>
    filter_upwards [hp, hr] with y hyp hyr
    apply propext
    have h₁ := Iff.of_eq hyp
    have h₂ := Iff.of_eq hyr
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.formulaEvent b P) ↔
      y ∈ S.formulaEvent (S.parent e) (S.formulaStep e P) at h₁
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.formulaEvent b R) ↔
      y ∈ S.formulaEvent (S.parent e) (S.formulaStep e R) at h₂
    change (y ∈ S.tile (S.parent e) ∧
      S.addressAffine e y ∈ S.formulaEvent b P ∩ S.formulaEvent b R) ↔
        y ∈ S.formulaEvent (S.parent e) (S.formulaStep e P) ∩
          S.formulaEvent (S.parent e) (S.formulaStep e R)
    simp only [Set.mem_inter_iff]
    tauto
  | disj P R hp hr =>
    filter_upwards [hp, hr] with y hyp hyr
    apply propext
    have h₁ := Iff.of_eq hyp
    have h₂ := Iff.of_eq hyr
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.formulaEvent b P) ↔
      y ∈ S.formulaEvent (S.parent e) (S.formulaStep e P) at h₁
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.formulaEvent b R) ↔
      y ∈ S.formulaEvent (S.parent e) (S.formulaStep e R) at h₂
    change (y ∈ S.tile (S.parent e) ∧
      S.addressAffine e y ∈ S.formulaEvent b P ∪ S.formulaEvent b R) ↔
        y ∈ S.formulaEvent (S.parent e) (S.formulaStep e P) ∪
          S.formulaEvent (S.parent e) (S.formulaStep e R)
    simp only [Set.mem_union]
    tauto
  | neg P hp =>
    filter_upwards [hp] with y hyp
    apply propext
    have h₁ := Iff.of_eq hyp
    change (y ∈ S.tile (S.parent e) ∧ S.addressAffine e y ∈ S.formulaEvent b P) ↔
      y ∈ S.formulaEvent (S.parent e) (S.formulaStep e P) at h₁
    change (y ∈ S.tile (S.parent e) ∧
      S.addressAffine e y ∈ S.tile b \ S.formulaEvent b P) ↔
        y ∈ S.tile (S.parent e) \ S.formulaEvent (S.parent e) (S.formulaStep e P)
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨hy, _, hn⟩
      exact ⟨hy, fun h => hn ((h₁.mpr h).2)⟩
    · rintro ⟨hy, hn⟩
      exact ⟨hy, htile y hy, fun h => hn (h₁.mp ⟨hy, h⟩)⟩

theorem measure_formula_refinement (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (P : ContactEventFormula Q B) :
    μ (S.formulaEvent b P) =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        ENNReal.ofReal S.lam⁻¹ * μ (S.formulaEvent (S.parent e) (S.formulaStep e P)) := by
  rw [S.measure_event_refinement μ b _ (S.formulaEvent_measurable b P) (S.formulaEvent_subset b P)]
  apply Finset.sum_congr rfl
  intro e he
  rw [measure_congr (S.addressPull_formula_ae μ b e (Finset.mem_filter.mp he).2 P)]

noncomputable def formulaProbability (μ : Measure T) (b : B) (P : ContactEventFormula Q B) : ℝ≥0∞ :=
  μ (S.formulaEvent b P) / μ (S.tile b)

theorem formulaProbability_empty (μ : Measure T) (b : B) :
    S.formulaProbability μ b .empty = 0 := by simp [formulaProbability, formulaEvent]

theorem formulaProbability_whole (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (positive : 0 < μ (S.tile b)) : S.formulaProbability μ b .whole = 1 :=
  ENNReal.div_self positive.ne' (S.tile_compact _).measure_lt_top.ne

theorem addressProbability_lt_top (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (e : E) : S.addressProbability μ e < ∞ := by
  unfold addressProbability
  exact ENNReal.div_lt_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (S.tile_compact _).measure_lt_top.ne)
    (positive _).ne'

theorem addressProbability_pos (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (e : E) : 0 < S.addressProbability μ e := by
  unfold addressProbability
  apply ENNReal.div_pos
  · apply mul_ne_zero
    · exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by linarith [S.lam_gt]))).ne'
    · exact (positive _).ne'
  · exact (S.tile_compact _).measure_lt_top.ne

theorem formulaProbability_le_one (μ : Measure T) [μ.IsAddHaarMeasure]
    (b : B) (positive : 0 < μ (S.tile b)) (P : ContactEventFormula Q B) :
    S.formulaProbability μ b P ≤ 1 := by
  apply (ENNReal.div_le_iff positive.ne' (S.tile_compact _).measure_lt_top.ne).2
  simpa using measure_mono (S.formulaEvent_subset b P)

/-- The contact-event equation is an actual Haar-conditioned Markov equation.
Tile positivity is structural here and derived for primitive SourceData. -/
theorem formulaProbability_refinement (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) (P : ContactEventFormula Q B) :
    S.formulaProbability μ b P =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        S.addressProbability μ e * S.formulaProbability μ (S.parent e) (S.formulaStep e P) := by
  unfold formulaProbability
  rw [S.measure_formula_refinement μ b P, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e he
  have hl := (Finset.mem_filter.mp he).2
  unfold addressProbability
  rw [hl]
  simp only [div_eq_mul_inv]
  have hc : μ (S.tile (S.parent e)) * (μ (S.tile (S.parent e)))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (positive _).ne' (S.tile_compact _).measure_lt_top.ne
  calc
    _ = ENNReal.ofReal S.lam⁻¹ * μ (S.formulaEvent (S.parent e) (S.formulaStep e P)) *
        (μ (S.tile b))⁻¹ * 1 := by ring
    _ = _ := by rw [← hc]; ring

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
