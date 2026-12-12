import Foundations.Substitutions.Geometry.ExactCanonicalEncoding

/-! A proved closed-form owner for every positive rational uniform roof.
No restriction on the ordered source word or relation law is imposed. -/
namespace Foundations.Substitutions.Geometry.UniformRoofOwner
open Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.PhysicalWordRealization

def owner (origin tileLength : ℚ) : ℤ := ⌊-origin/tileLength⌋

theorem owner_bounds (origin tileLength : ℚ) (positive : 0 < tileLength) :
    origin+(owner origin tileLength : ℚ)*tileLength ≤ 0 ∧
      0 < origin+((owner origin tileLength : ℚ)+1)*tileLength := by
  have lower := Int.floor_le (-origin/tileLength)
  have upper := Int.lt_floor_add_one (-origin/tileLength)
  have lower' := (le_div_iff₀ positive).mp lower
  have upper' := (div_lt_iff₀ positive).mp upper
  change origin+(⌊-origin/tileLength⌋ : ℚ)*tileLength ≤ 0 ∧
    0 < origin+((⌊-origin/tileLength⌋ : ℚ)+1)*tileLength
  constructor <;> linarith

theorem uniform_endpoint (tileLength origin : ℝ) {A : Type*} [Fintype A] [DecidableEq A]
    (label : ℤ → A) (i : ℤ) :
    endpoint (fun _ => tileLength) label origin i = origin+(i : ℝ)*tileLength := by
  have unique := endpoints_unique label (fun _ => tileLength) origin
    (fun i => origin+(i : ℝ)*tileLength) (by simp) (by intro i; push_cast; ring)
  exact (congrFun unique i).symm

theorem owner_owns_zero {A : Type*} [Fintype A] [DecidableEq A]
    (σ : Substitution A) (word : LegalBiInfiniteWord σ) (origin tileLength : ℚ)
    (positive : 0 < tileLength) :
    OwnsZero (realizeWord σ (fun _ => (tileLength : ℝ))
      (fun _ => Rat.cast_pos.mpr positive) word (origin : ℝ)) (owner origin tileLength) := by
  have bounds := owner_bounds origin tileLength positive
  change endpoint (fun _ => (tileLength : ℝ)) word.label (origin : ℝ) _ ≤ 0 ∧
    0 < endpoint (fun _ => (tileLength : ℝ)) word.label (origin : ℝ) _
  rw [uniform_endpoint,uniform_endpoint]
  exact_mod_cast bounds

/-- Any correct owner search returns this same closed form on a uniform roof.
Its uniqueness follows from the half-open physical intervals. -/
theorem owner_eq_of_bounds (origin tileLength : ℚ) (positive : 0 < tileLength) (i : ℤ)
    (bounds : origin+(i : ℚ)*tileLength ≤ 0 ∧
      0 < origin+((i : ℚ)+1)*tileLength) : i = owner origin tileLength := by
  have correct := owner_bounds origin tileLength positive
  rcases lt_trichotomy i (owner origin tileLength) with before | same | after
  · have order : (i : ℚ)+1 ≤ (owner origin tileLength : ℚ) := by exact_mod_cast (show i+1 ≤ owner origin tileLength by omega)
    have multiplied := mul_le_mul_of_nonneg_right order positive.le
    linarith [bounds.2,correct.1]
  · exact same
  · have order : (owner origin tileLength : ℚ)+1 ≤ (i : ℚ) := by exact_mod_cast (show owner origin tileLength+1 ≤ i by omega)
    have multiplied := mul_le_mul_of_nonneg_right order positive.le
    linarith [bounds.1,correct.2]

#print axioms owner_bounds

def owns (origin tileLength : ℚ) (i : ℤ) : Bool :=
  decide (origin+(i : ℚ)*tileLength ≤ 0 ∧ 0 < origin+((i : ℚ)+1)*tileLength)

def searchedOwner (origin tileLength : ℚ) (positive : 0 < tileLength) : ℤ :=
  ExactCanonicalEncoding.searchOwner (owns origin tileLength)
    ⟨owner origin tileLength,by simpa [owns] using owner_bounds origin tileLength positive⟩

theorem searchedOwner_eq_owner (origin tileLength : ℚ) (positive : 0 < tileLength) :
    searchedOwner origin tileLength positive = owner origin tileLength := by
  apply owner_eq_of_bounds origin tileLength positive
  have found : owns origin tileLength (searchedOwner origin tileLength positive) = true := by
    unfold searchedOwner
    exact ExactCanonicalEncoding.searchOwner_correct _ _
  exact of_decide_eq_true found

/-- A uniform rational roof can normalize directly, without sign search. -/
def normalizeWord {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}
    (word : LegalBiInfiniteWord σ) (origin tileLength : ℚ) :
    ExactCanonicalEncoding.WordEncoding σ 1 :=
  ⟨word.repoint (owner origin tileLength),
    Vector.ofFn (fun _ => origin+(owner origin tileLength : ℚ)*tileLength)⟩

theorem normalizeWord_correct {A : Type*} [Fintype A] [DecidableEq A] {σ : Substitution A}
    (word : LegalBiInfiniteWord σ) (origin tileLength : ℚ) (positive : 0 < tileLength) :
    realizeWord σ (fun _ => (tileLength : ℝ)) (fun _ => Rat.cast_pos.mpr positive)
      (normalizeWord word origin tileLength).word
      (((normalizeWord word origin tileLength).origin.get 0 : ℚ) : ℝ) =
      (canonicalize (realizeWord σ (fun _ => (tileLength : ℝ))
        (fun _ => Rat.cast_pos.mpr positive) word (origin : ℝ))).val := by
  let C := realizeWord σ (fun _ => (tileLength : ℝ)) (fun _ => Rat.cast_pos.mpr positive) word (origin : ℝ)
  let k := owner origin tileLength
  have normalized : OwnsZero (reindex C k) 0 := by
    simpa [OwnsZero,reindex,add_comm] using owner_owns_zero σ word origin tileLength positive
  have same := canonical_unique ⟨reindex C k,normalized⟩ (canonicalize C)
    ((reindex_same_physical_tiling C k).trans (canonicalize_same_physical C).symm)
  have value : ((origin+(k : ℚ)*tileLength : ℚ) : ℝ) =
      endpoint (fun _ => (tileLength : ℝ)) word.label (origin : ℝ) k := by
    rw [uniform_endpoint]
    push_cast
    rfl
  change realizeWord σ _ _ (word.repoint k)
    (((Vector.ofFn (fun _ : Fin 1 => origin+(k : ℚ)*tileLength)).get 0 : ℚ) : ℝ) = _
  simp only [Vector.get_ofFn]
  rw [value,realization_repoint]
  exact congrArg Subtype.val same

#print axioms searchedOwner_eq_owner
#print axioms normalizeWord_correct
end Foundations.Substitutions.Geometry.UniformRoofOwner
