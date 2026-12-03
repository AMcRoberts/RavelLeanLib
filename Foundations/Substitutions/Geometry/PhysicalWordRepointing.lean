import Foundations.Substitutions.Geometry.PhysicalWordRealization

/-! A change of the indexed seed tile is a reindexing, not a new physical
tiling. This reduces physical translation compatibility to concrete word and
origin identities, without requiring equality of history marks. -/
namespace Foundations.Substitutions.Geometry.PhysicalWordRealization
open Foundations.WordSubstitution
variable {A : Type*} [Fintype A] [DecidableEq A]

def LegalBiInfiniteWord.repoint {σ : Substitution A} (word : LegalBiInfiniteWord σ) (k : ℤ) :
    LegalBiInfiniteWord σ where
  label i := word.label (i+k)
  legal i n := by
    simpa [add_assoc,add_left_comm,add_comm] using word.legal (i+k) n

noncomputable def reindex {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (k : ℤ) : Configuration σ length where
  label i := C.label (i+k)
  endpoint i := C.endpoint (i+k)
  increasing := by intro i j ordered; exact C.increasing (by omega)
  length_eq := by intro i; simpa [add_assoc,add_comm,add_left_comm] using C.length_eq (i+k)
  covers := by
    intro x
    obtain ⟨i,left,right⟩ := C.covers x
    refine ⟨i-k,?_,?_⟩
    · simpa using left
    · convert right using 1
      congr 1
      omega
  legal i n := by
    simpa [add_assoc,add_left_comm,add_comm] using C.legal (i+k) n

omit [Fintype A] [DecidableEq A] in
theorem tileSet_reindex {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (k : ℤ) : tileSet (reindex C k) = tileSet C := by
  ext tile
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i+k,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨i-k,?_⟩
    simp [reindex]

theorem reindex_same_physical_tiling {σ : Substitution A} {length : A → ℝ}
    (C : Configuration σ length) (k : ℤ) :
    (Quotient.mk _ (reindex C k) : PhysicalTiling σ length) = Quotient.mk _ C :=
  Quotient.sound (tileSet_reindex C k)

/-- The endpoint sequence is uniquely determined by its origin and exact
successor lengths, including the negative tail. -/
theorem endpoints_unique (label : ℤ → A) (length : A → ℝ) (origin : ℝ)
    (points : ℤ → ℝ) (zero : points 0 = origin)
    (step : ∀ i, points (i+1) = points i+length (label i)) :
    points = endpoint length label origin := by
  have positive : ∀ n : ℕ, points (n : ℤ) = endpoint length label origin (n : ℤ) := by
    intro n
    induction n with
    | zero => simpa [endpoint_zero] using zero
    | succ n ih =>
      have index : ((n+1 : ℕ) : ℤ) = (n : ℤ)+1 := by omega
      rw [index,step,endpoint_step,ih]
  have negative : ∀ n : ℕ, points (-(n : ℤ)) = endpoint length label origin (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa [endpoint_zero] using zero
    | succ n ih =>
      have left := step (-((n+1 : ℕ) : ℤ))
      have right := endpoint_step length label origin (-((n+1 : ℕ) : ℤ))
      have index : -((n+1 : ℕ) : ℤ)+1 = -(n : ℤ) := by omega
      rw [index,ih] at left
      rw [index] at right
      linarith
  funext i
  cases i with
  | ofNat n => exact positive n
  | negSucc n => exact negative (n+1)

theorem realization_repoint (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ) (origin : ℝ) (k : ℤ) :
    realizeWord σ length positive (word.repoint k)
        (endpoint length word.label origin k) =
      reindex (realizeWord σ length positive word origin) k := by
  apply Configuration.ext
  · rfl
  · symm
    apply endpoints_unique
    · simp [reindex,realizeWord]
    · intro i
      simpa [reindex,realizeWord,LegalBiInfiniteWord.repoint,add_assoc,add_comm,add_left_comm]
        using endpoint_step length word.label origin (i+k)

/-- A phase producer may choose a different seed tile after translation.
Correct repointing and the exact origin shift still give the same physical
translation; equality of the two history records is unnecessary. -/
theorem physical_translation_after_repoint (σ : Substitution A) (length : A → ℝ)
    (positive : ∀ a, 0 < length a) (word : LegalBiInfiniteWord σ)
    (origin t : ℝ) (k : ℤ) :
    realizePhysical σ length positive (word.repoint k)
        (endpoint length word.label origin k+t) =
      physicalTranslate t (realizePhysical σ length positive word origin) := by
  rw [physical_realization_translation]
  have physical : realizePhysical σ length positive (word.repoint k)
      (endpoint length word.label origin k) = realizePhysical σ length positive word origin := by
    change Quotient.mk _ _ = Quotient.mk _ _
    rw [realization_repoint]
    exact reindex_same_physical_tiling _ k
  rw [physical]

#print axioms realization_repoint
#print axioms physical_translation_after_repoint
end Foundations.Substitutions.Geometry.PhysicalWordRealization
