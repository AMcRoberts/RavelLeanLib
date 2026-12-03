import Foundations.Substitutions.Geometry.PhysicalWordRealization

/-! Construct a legal physical tiling from a cofinal actual ancestor history.
All finite words are certified by the source substitution. This is a seed-to-
tiling producer; it does not assume or supply a compact phase-to-seed map. -/
namespace Foundations.Substitutions.Geometry.HistoryPhysicalRealization
open Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.PointedHistory
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.PhysicalWordRealization

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}

/-- Signed positions in a marked word are literal indices in its full word. -/
theorem centeredAt_full_index (s : MarkedWord A) (i : ℤ)
    (lower : -(s.pre.length : ℤ) ≤ i) :
    centeredAt s i = s.full[((s.pre.length : ℤ)+i).toNat]? := by
  cases i with
  | ofNat n =>
    have index : ((s.pre.length : ℤ)+(n : ℤ)).toNat = s.pre.length+n := by omega
    change (s.label :: s.post)[n]? =
      (s.pre ++ s.label :: s.post)[((s.pre.length : ℤ)+(n : ℤ)).toNat]?
    rw [index,List.getElem?_append_right (by omega)]
    simp
  | negSucc n =>
    have bound : n < s.pre.length := by omega
    have index : ((s.pre.length : ℤ)+Int.negSucc n).toNat = s.pre.length-1-n := by omega
    change s.pre.reverse[n]? = (s.pre ++ s.label :: s.post)[((s.pre.length : ℤ)+Int.negSucc n).toNat]?
    rw [index,List.getElem?_append_left (by omega),List.getElem?_reverse bound]

/-- Every decoded finite block is an actual subword of a finite ancestor
iterate. The required level is chosen explicitly from the seed's cofinality. -/
def legalWordOfHistory (H : CofinalHistory σ) : LegalBiInfiniteWord σ where
  label := H.label
  legal i n := by
    let radius := i.natAbs+n+1
    let depth := H.depthForRadius radius
    let s := H.toHistory.level depth
    let start := ((s.pre.length : ℤ)+i).toNat
    have left_size : radius ≤ s.pre.length := (H.fills radius).1
    have right_size : radius ≤ s.post.length := (H.fills radius).2
    have ilo : -(i.natAbs : ℤ) ≤ i := by
      simpa only [Int.natAbs_neg,neg_neg] using
        neg_le_neg (show -i ≤ ((-i).natAbs : ℤ) from Int.le_natAbs)
    have ihi : i ≤ (i.natAbs : ℤ) := Int.le_natAbs
    have lower : -(s.pre.length : ℤ) ≤ i := by dsimp [radius] at left_size; omega
    have start_eq : (start : ℤ) = (s.pre.length : ℤ)+i := by dsimp [start]; omega
    have room : start+n ≤ s.full.length := by
      simp only [MarkedWord.full,List.length_append,List.length_cons]
      dsimp [radius] at right_size
      omega
    have block : (List.range n).map (fun j : ℕ => H.label (i+(j : ℤ))) =
        (s.full.drop start).take n := by
      apply List.ext_getElem?
      intro j
      by_cases inside : j < n
      · have offset : start+j < s.full.length := by omega
        have lo : -(s.pre.length : ℤ) ≤ i+(j : ℤ) := by omega
        have index : ((s.pre.length : ℤ)+(i+(j : ℤ))).toNat = start+j := by omega
        have present : centeredAt s (i+(j : ℤ)) = some (s.full[start+j]'offset) := by
          rw [centeredAt_full_index s _ lo,index,List.getElem?_eq_getElem offset]
        have decoded := H.agrees_with_every_level depth (i+(j : ℤ)) _ present
        have full_some : s.full[start+j]? = some (H.label (i+(j : ℤ))) := by
          rw [List.getElem?_eq_getElem offset,decoded]
        simp only [List.getElem?_map,List.getElem?_range inside,Option.map_some]
        rw [List.getElem?_take_of_lt inside,List.getElem?_drop]
        simpa [Nat.add_comm] using full_some.symm
      · have left_none : ((List.range n).map (fun j : ℕ => H.label (i+(j : ℤ))))[j]? = none := by
          apply List.getElem?_eq_none
          simpa using Nat.le_of_not_gt inside
        have right_none : ((s.full.drop start).take n)[j]? = none := by
          apply List.getElem?_eq_none
          simp only [List.length_take,List.length_drop]
          omega
        rw [left_none,right_none]
    refine ⟨depth,H.ancestor depth,?_⟩
    rw [← H.toHistory.level_full depth,block]
    exact (List.take_prefix n (s.full.drop start)).isInfix.trans
      (List.drop_suffix start s.full).isInfix

noncomputable def realizeHistory (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (origin : ℝ) : Configuration σ length :=
  realizeWord σ length positive (legalWordOfHistory H) origin

noncomputable def realizeHistoryPhysical (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (origin : ℝ) : PhysicalTiling σ length :=
  realizePhysical σ length positive (legalWordOfHistory H) origin

theorem realization_uses_actual_history (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (origin : ℝ) :
    (realizeHistory H length positive origin).label = H.label := rfl

theorem physical_translation (H : CofinalHistory σ) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (origin t : ℝ) :
    realizeHistoryPhysical H length positive (origin+t) =
      physicalTranslate t (realizeHistoryPhysical H length positive origin) :=
  physical_realization_translation σ length positive (legalWordOfHistory H) origin t

#print axioms legalWordOfHistory
#print axioms realizeHistoryPhysical
#print axioms physical_translation
end Foundations.Substitutions.Geometry.HistoryPhysicalRealization
