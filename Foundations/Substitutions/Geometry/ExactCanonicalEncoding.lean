import Foundations.Substitutions.Geometry.CanonicalPhysicalEncoding

/-! Executable canonical word/origin encoding. All coordinates are rational
vectors. Ownership uses a supplied exact sign procedure with a correctness
proof; real interpretation is never called by the executable search. -/
namespace Foundations.Substitutions.Geometry.ExactCanonicalEncoding
open Foundations.WordSubstitution
open Foundations.Substitutions.Geometry
open PhysicalWordRealization
open ExactPhysicalCoordinates
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A} {rank : ℕ}

structure WordEncoding (σ : Substitution A) (rank : ℕ) where
  word : LegalBiInfiniteWord σ
  origin : Coordinates rank

/-- Translation acts on the common code directly. No ancestor history is
reconstructed, and the ordered source word is retained. -/
def translateCode (time : Coordinates rank) (code : WordEncoding σ rank) : WordEncoding σ rank :=
  ⟨code.word,ExactPhysicalCoordinates.add code.origin time⟩

theorem translateCode_correct (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (time : Coordinates rank) (evaluate : (Fin rank → ℚ) →+ ℝ)
    (positive : ∀ a, 0 < evaluate (coordinateFunction (weights a))) :
    realizePhysical σ (fun a => evaluate (coordinateFunction (weights a))) positive
        (translateCode time code).word (evaluate (coordinateFunction (translateCode time code).origin)) =
      physicalTranslate (evaluate (coordinateFunction time))
        (realizePhysical σ (fun a => evaluate (coordinateFunction (weights a))) positive
          code.word (evaluate (coordinateFunction code.origin))) := by
  simp only [translateCode,ExactPhysicalCoordinates.coordinateFunction_add,map_add]
  exact physical_realization_translation σ _ positive code.word _ _

def owns (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (sign : Coordinates rank → Ordering) (i : ℤ) : Bool :=
  decide (sign (ExactPhysicalCoordinates.endpoint weights code.word.label code.origin i) ≠ .gt) &&
    decide (sign (ExactPhysicalCoordinates.endpoint weights code.word.label code.origin (i+1)) = .gt)

private theorem radius_exists (owns : ℤ → Bool) (covered : ∃ i, owns i = true) :
    ∃ n : ℕ, (owns (n : ℤ) || owns (-(n : ℤ))) = true := by
  obtain ⟨i,hi⟩ := covered
  cases i with
  | ofNat n => exact ⟨n,by simp only [Bool.or_eq_true]; exact Or.inl hi⟩
  | negSucc n =>
    refine ⟨n+1,?_⟩
    have index : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [index] at hi
    simp only [Bool.or_eq_true]
    exact Or.inr hi

/-- The proof guarantees eventual finite completion. It is erased when this
procedure executes; there is no real-valued or approximate search operation. -/
def searchOwner (owns : ℤ → Bool) (covered : ∃ i, owns i = true) : ℤ :=
  let n := Nat.find (radius_exists owns covered)
  if owns (n : ℤ) then (n : ℤ) else -(n : ℤ)

theorem searchOwner_correct (owns : ℤ → Bool) (covered : ∃ i, owns i = true) :
    owns (searchOwner owns covered) = true := by
  let n := Nat.find (radius_exists owns covered)
  have found : (owns (n : ℤ) || owns (-(n : ℤ))) = true := Nat.find_spec (radius_exists owns covered)
  simp only [Bool.or_eq_true] at found
  change owns (if owns (n : ℤ) then (n : ℤ) else -(n : ℤ)) = true
  by_cases left : owns (n : ℤ) = true
  · simp only [left,↓reduceIte]
  · simp only [if_neg left]
    exact found.resolve_left left

def canonicalize (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (sign : Coordinates rank → Ordering) (covered : ∃ i, owns weights code sign i = true) :
    WordEncoding σ rank :=
  let k := searchOwner (owns weights code sign) covered
  ⟨code.word.repoint k,ExactPhysicalCoordinates.endpoint weights code.word.label code.origin k⟩

theorem owns_correct (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (sign : Coordinates rank → Ordering) (evaluate : (Fin rank → ℚ) →+ ℝ)
    (correct : ∀ v, (sign v ≠ .gt ↔ evaluate (coordinateFunction v) ≤ 0) ∧
      (sign v = .gt ↔ 0 < evaluate (coordinateFunction v)))
    (positive : ∀ a, 0 < evaluate (coordinateFunction (weights a))) (i : ℤ) :
    owns weights code sign i = true ↔
      OwnsZero (realizeWord σ (fun a => evaluate (coordinateFunction (weights a))) positive
        code.word (evaluate (coordinateFunction code.origin))) i := by
  simp only [owns,Bool.and_eq_true,decide_eq_true_eq]
  rw [(correct _).1,(correct _).2]
  simp only [ExactPhysicalCoordinates.endpoint_interpretation,OwnsZero,realizeWord]

theorem ownership_available (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (sign : Coordinates rank → Ordering) (evaluate : (Fin rank → ℚ) →+ ℝ)
    (correct : ∀ v, (sign v ≠ .gt ↔ evaluate (coordinateFunction v) ≤ 0) ∧
      (sign v = .gt ↔ 0 < evaluate (coordinateFunction v)))
    (positive : ∀ a, 0 < evaluate (coordinateFunction (weights a))) :
    ∃ i, owns weights code sign i = true := by
  obtain ⟨i,hi⟩ := (realizeWord σ (fun a => evaluate (coordinateFunction (weights a))) positive
    code.word (evaluate (coordinateFunction code.origin))).covers 0
  exact ⟨i,(owns_correct weights code sign evaluate correct positive i).mpr hi⟩

/-- Executable canonicalization agrees with the unique semantic encoding.
The only mathematical requirements are positive lengths and correct exact
signs, independent of the project law. -/
theorem canonicalize_correct (weights : A → Coordinates rank) (code : WordEncoding σ rank)
    (sign : Coordinates rank → Ordering) (evaluate : (Fin rank → ℚ) →+ ℝ)
    (correct : ∀ v, (sign v ≠ .gt ↔ evaluate (coordinateFunction v) ≤ 0) ∧
      (sign v = .gt ↔ 0 < evaluate (coordinateFunction v)))
    (positive : ∀ a, 0 < evaluate (coordinateFunction (weights a)))
    (covered : ∃ i, owns weights code sign i = true) :
    realizeWord σ (fun a => evaluate (coordinateFunction (weights a))) positive
        (canonicalize weights code sign covered).word
        (evaluate (coordinateFunction (canonicalize weights code sign covered).origin)) =
      (PhysicalWordRealization.canonicalize
        (realizeWord σ (fun a => evaluate (coordinateFunction (weights a))) positive
          code.word (evaluate (coordinateFunction code.origin)))).val := by
  let C := realizeWord σ (fun a => evaluate (coordinateFunction (weights a))) positive
    code.word (evaluate (coordinateFunction code.origin))
  let k := searchOwner (owns weights code sign) covered
  have ownsK : OwnsZero C k :=
    (owns_correct weights code sign evaluate correct positive k).mp (searchOwner_correct _ covered)
  have canon : OwnsZero (reindex C k) 0 := by
    simpa [OwnsZero,reindex,add_comm] using ownsK
  have same := canonical_unique (⟨reindex C k,canon⟩)
    (PhysicalWordRealization.canonicalize C)
    ((reindex_same_physical_tiling C k).trans (canonicalize_same_physical C).symm)
  change realizeWord σ _ positive (code.word.repoint k)
    (evaluate (coordinateFunction (ExactPhysicalCoordinates.endpoint weights code.word.label code.origin k))) = _
  rw [ExactPhysicalCoordinates.endpoint_interpretation,realization_repoint]
  exact congrArg Subtype.val same

#print axioms canonicalize_correct
end Foundations.Substitutions.Geometry.ExactCanonicalEncoding
