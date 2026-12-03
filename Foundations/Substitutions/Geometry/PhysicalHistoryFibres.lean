import Foundations.Substitutions.Geometry.PhysicalWordRepointing
import Foundations.Substitutions.Geometry.HistoryPhysicalRealization
import Foundations.Substitutions.Geometry.ExactPhysicalCoordinates

/-! Exact fibres of the history-to-physical decoder. Forgetting the marked
tile identifies precisely integer reindexings, not arbitrary histories with
equal aggregate counts or equal projected coordinates. -/
namespace Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.WordSubstitution
open Foundations.Substitutions.ComponentActions.NestedSourceHistory
open Foundations.Substitutions.Geometry.HistoryPhysicalRealization

private theorem successor_of_same_range (f g : ℤ → ℝ)
    (hf : StrictMono f) (hg : StrictMono g) (range : Set.range f = Set.range g)
    (i j : ℤ) (aligned : f i = g j) : f (i+1) = g (j+1) := by
  obtain ⟨k,hk⟩ := (range ▸ (show f (i+1) ∈ Set.range f from ⟨i+1,rfl⟩))
  obtain ⟨h,hh⟩ := (range.symm ▸ (show g (j+1) ∈ Set.range g from ⟨j+1,rfl⟩))
  have jk : j < k := hg.lt_iff_lt.mp (by rw [hk,← aligned]; exact hf (by omega))
  have ih : i < h := hf.lt_iff_lt.mp (by rw [hh,aligned]; exact hg (by omega))
  have hi : h ≤ i+1 := hf.le_iff_le.mp (by rw [hh,← hk]; exact hg.monotone (by omega))
  have heq : h = i+1 := by omega
  simpa [heq] using hh

private theorem alignment_of_same_range (f g : ℤ → ℝ)
    (hf : StrictMono f) (hg : StrictMono g) (range : Set.range f = Set.range g)
    (k : ℤ) (zero : f 0 = g k) : ∀ i, f i = g (i+k) := by
  have next := successor_of_same_range f g hf hg range
  have pos : ∀ n : ℕ, f (n : ℤ) = g ((n : ℤ)+k) := by
    intro n
    induction n with
    | zero => simpa using zero
    | succ n ih => simpa [add_assoc,add_comm,add_left_comm] using next _ _ ih
  have neg : ∀ n : ℕ, f (-(n : ℤ)) = g (-(n : ℤ)+k) := by
    intro n
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      obtain ⟨j,hj⟩ := (range ▸ (show f (-((n+1 : ℕ) : ℤ)) ∈ Set.range f from ⟨_,rfl⟩))
      have step := next (-((n+1 : ℕ) : ℤ)) j hj.symm
      have index : -((n+1 : ℕ) : ℤ)+1 = -(n : ℤ) := by omega
      rw [index,ih] at step
      have jeq := hg.injective step
      have jvalue : j = -((n+1 : ℕ) : ℤ)+k := by omega
      simpa [jvalue] using hj.symm
  intro i
  cases i with
  | ofNat n => exact pos n
  | negSucc n => exact neg (n+1)

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A} {length : A → ℝ}

omit [Fintype A] [DecidableEq A] in
private theorem legal_word_ext {u v : LegalBiInfiniteWord σ}
    (labels : u.label = v.label) : u = v := by
  cases u
  cases v
  cases labels
  rfl

/-- The physical quotient forgets exactly the integer index mark. -/
theorem same_physical_iff_reindex (C D : Configuration σ length) :
    (Quotient.mk _ C : PhysicalTiling σ length) = Quotient.mk _ D ↔
      ∃ k : ℤ, C = reindex D k := by
  constructor
  · intro same
    have tiles : tileSet C = tileSet D := Quotient.exact same
    have range : Set.range C.endpoint = Set.range D.endpoint := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := tiles ▸ (show (C.endpoint i,C.label i) ∈ tileSet C from ⟨i,rfl⟩)
        exact ⟨j,congrArg Prod.fst hj⟩
      · rintro ⟨i,rfl⟩
        obtain ⟨j,hj⟩ := tiles.symm ▸ (show (D.endpoint i,D.label i) ∈ tileSet D from ⟨i,rfl⟩)
        exact ⟨j,congrArg Prod.fst hj⟩
    obtain ⟨k,hk⟩ := range ▸ (show C.endpoint 0 ∈ Set.range C.endpoint from ⟨0,rfl⟩)
    have points := alignment_of_same_range C.endpoint D.endpoint C.increasing D.increasing range k hk.symm
    refine ⟨k,Configuration.ext ?_ (funext points)⟩
    funext i
    obtain ⟨j,hj⟩ := tiles ▸ (show (C.endpoint i,C.label i) ∈ tileSet C from ⟨i,rfl⟩)
    have jeq : j = i+k := D.increasing.injective ((congrArg Prod.fst hj).trans (points i))
    simpa [reindex,jeq] using (congrArg Prod.snd hj).symm
  · rintro ⟨k,rfl⟩
    exact reindex_same_physical_tiling D k

/-- Full history fibres retain the ordered decoded word and the corresponding
origin. This characterization has no restriction on the substitution. -/
theorem history_physical_eq_iff (H K : CofinalHistory σ)
    (positive : ∀ a, 0 < length a) (originH originK : ℝ) :
    realizeHistoryPhysical H length positive originH =
        realizeHistoryPhysical K length positive originK ↔
      ∃ k : ℤ, (∀ i, H.label i = K.label (i+k)) ∧
        originH = endpoint length K.label originK k := by
  change (Quotient.mk _ (realizeHistory H length positive originH) : PhysicalTiling σ length) =
      Quotient.mk _ (realizeHistory K length positive originK) ↔ _
  rw [same_physical_iff_reindex]
  constructor
  · rintro ⟨k,same⟩
    refine ⟨k,?_,?_⟩
    · intro i
      exact congrArg (fun C : Configuration σ length => C.label i) same
    · have zero := congrArg (fun C : Configuration σ length => C.endpoint 0) same
      simpa [realizeHistory,realizeWord,reindex,endpoint_zero,legalWordOfHistory] using zero
  · rintro ⟨k,labels,origin⟩
    refine ⟨k,?_⟩
    have word : legalWordOfHistory H = (legalWordOfHistory K).repoint k := by
      apply legal_word_ext
      exact funext labels
    change realizeWord σ length positive (legalWordOfHistory H) originH = _
    rw [word,origin]
    exact realization_repoint σ length positive (legalWordOfHistory K) originK k

/-- Physical covariance is equivalent to an ordered-word alignment and an
origin equation. The producer is allowed to change its marked ancestor. -/
theorem history_translation_eq_iff (H K : CofinalHistory σ)
    (positive : ∀ a, 0 < length a) (originH originK t : ℝ) :
    realizeHistoryPhysical H length positive originH =
        physicalTranslate t (realizeHistoryPhysical K length positive originK) ↔
      ∃ k : ℤ, (∀ i, H.label i = K.label (i+k)) ∧
        originH = endpoint length K.label originK k+t := by
  rw [← physical_translation K length positive originK t,history_physical_eq_iff]
  have shifted : endpoint length K.label (originK+t) =
      fun i => endpoint length K.label originK i+t := by
    funext i
    cases i <;> simp [endpoint] <;> ring
  rw [shifted]

/-- The same complete fibre test expressed in exact rational power-basis
coordinates. Real interpretation supplies only the correctness theorem. -/
theorem exact_history_translation_eq_iff {rank : ℕ}
    (H K : CofinalHistory σ)
    (weights : A → ExactPhysicalCoordinates.Coordinates rank)
    (originH originK time : ExactPhysicalCoordinates.Coordinates rank)
    (evaluate : (Fin rank → ℚ) →+ ℝ) (faithful : Function.Injective evaluate)
    (positive : ∀ a, 0 < evaluate (ExactPhysicalCoordinates.coordinateFunction (weights a))) :
    realizeHistoryPhysical H
        (fun a => evaluate (ExactPhysicalCoordinates.coordinateFunction (weights a))) positive
        (evaluate (ExactPhysicalCoordinates.coordinateFunction originH)) =
      physicalTranslate (evaluate (ExactPhysicalCoordinates.coordinateFunction time))
        (realizeHistoryPhysical K
          (fun a => evaluate (ExactPhysicalCoordinates.coordinateFunction (weights a))) positive
          (evaluate (ExactPhysicalCoordinates.coordinateFunction originK))) ↔
      ∃ k : ℤ, (∀ i, H.label i = K.label (i+k)) ∧
        ExactPhysicalCoordinates.coordinateFunction originH =
          ExactPhysicalCoordinates.coordinateFunction
            (ExactPhysicalCoordinates.add
              (ExactPhysicalCoordinates.endpoint weights K.label originK k) time) := by
  rw [history_translation_eq_iff]
  simp only [ExactPhysicalCoordinates.coordinateFunction_add]
  constructor
  · rintro ⟨k,labels,origin⟩
    exact ⟨k,labels,faithful (by
      simpa only [map_add,ExactPhysicalCoordinates.endpoint_interpretation] using origin)⟩
  · rintro ⟨k,labels,origin⟩
    exact ⟨k,labels,by
      simpa only [map_add,ExactPhysicalCoordinates.endpoint_interpretation] using congrArg evaluate origin⟩

#print axioms same_physical_iff_reindex
#print axioms history_physical_eq_iff
#print axioms exact_history_translation_eq_iff
end Foundations.Substitutions.Geometry.PhysicalWordRealization
