import Foundations.Substitutions.Dynamics.SubstitutionMagnus

/-! Exact finite operators in every degree. Their off-diagonal entries are
generated from ordered image words. The diagonal blocks and characteristic
polynomials are derived, rather than inferred from experimental spectra. -/

namespace Foundations.Substitutions.Dynamics.SubstitutionMagnus

open Foundations.WordSubstitution

variable {A : Type*} [DecidableEq A]

def tensorBlock (σ : Substitution A) (n : ℕ) :
    Matrix (Fin n → A) (Fin n → A) ℤ :=
  fun u v => ∏ i, ((σ (v i)).count (u i) : ℤ)

theorem diagonalCount_ofFn (σ : Substitution A) (n : ℕ) (u v : Fin n → A) :
    (diagonalCount σ (List.ofFn v) (List.ofFn u) : ℤ) = tensorBlock σ n u v := by
  induction n with
  | zero => simp [diagonalCount, tensorBlock]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [diagonalCount, Nat.cast_mul, tensorBlock, Fin.prod_univ_succ]
    exact congrArg (((σ (v 0)).count (u 0) : ℤ) * ·)
      (ih (fun i => u i.succ) (fun i => v i.succ))

theorem expand_tensorBlock (σ : Substitution A) (n : ℕ) (u v : Fin n → A) :
    ((expand σ (List.ofFn v)).count (List.ofFn u) : ℤ) = tensorBlock σ n u v := by
  rw [expand_diagonal_count σ _ _ (by simp)]
  exact diagonalCount_ofFn σ n u v

/-- A finite basis containing precisely the words through the given degree. -/
@[reducible] def DegreeIndex (A : Type*) : ℕ → Type _
  | 0 => Fin 0 → A
  | n + 1 => DegreeIndex A n ⊕ (Fin (n + 1) → A)

instance [Fintype A] (n : ℕ) : Fintype (DegreeIndex A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 0 → A))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (DegreeIndex A n ⊕ (Fin (n + 1) → A)))

instance (n : ℕ) : DecidableEq (DegreeIndex A n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (Fin 0 → A))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (DegreeIndex A n ⊕ (Fin (n + 1) → A)))

def basisWord : (n : ℕ) → DegreeIndex A n → List A
  | 0, v => List.ofFn v
  | _ + 1, Sum.inl v => basisWord _ v
  | _ + 1, Sum.inr v => List.ofFn v

theorem basisWord_length_le (n : ℕ) (v : DegreeIndex A n) :
    (basisWord n v).length ≤ n := by
  induction n with
  | zero => change (List.ofFn (v : Fin 0 → A)).length ≤ 0; rw [List.length_ofFn]
  | succ n ih =>
    cases v with
    | inl v => exact (ih v).trans (Nat.le_succ n)
    | inr v => simp [basisWord]

/-- Every coupling entry is an exact coefficient of the source-generated
polynomial. No certificate table or fitted parameter is supplied. -/
def couplingBlock (σ : Substitution A) (n : ℕ) :
    Matrix (Fin (n + 1) → A) (DegreeIndex A n) ℤ :=
  fun u v => ((expand σ (basisWord n v)).count (List.ofFn u) : ℤ)

def finiteAction (σ : Substitution A) : (n : ℕ) → Matrix (DegreeIndex A n) (DegreeIndex A n) ℤ
  | 0 => tensorBlock σ 0
  | n + 1 => Matrix.fromBlocks (finiteAction σ n) 0 (couplingBlock σ n) (tensorBlock σ (n + 1))

/-- The block construction is exactly the truncated ordered action at
every entry. In particular its zero upper blocks are proved from degree
preservation, including for singular and erasing substitutions. -/
theorem finiteAction_coeff (σ : Substitution A) (n : ℕ) (u v : DegreeIndex A n) :
    finiteAction σ n u v = ((expand σ (basisWord n v)).count (basisWord n u) : ℤ) := by
  induction n with
  | zero => exact (expand_tensorBlock σ 0 u v).symm
  | succ n ih =>
    cases u with
    | inl u =>
      cases v with
      | inl v => exact ih u v
      | inr v =>
        change (0 : ℤ) = ((expand σ (List.ofFn v)).count (basisWord n u) : ℤ)
        have hn : basisWord n u ∉ expand σ (List.ofFn v) := by
          intro h
          have hd := expand_length_le σ h
          have hu := basisWord_length_le n u
          simp only [List.length_ofFn] at hd
          omega
        rw [List.count_eq_zero.mpr hn]
        rfl
    | inr u =>
      cases v with
      | inl v => rfl
      | inr v => exact (expand_tensorBlock σ (n + 1) u v).symm

variable [Fintype A]

/-- Closed characteristic-polynomial factorization of every truncation. -/
theorem finiteAction_charpoly (σ : Substitution A) (n : ℕ) :
    (finiteAction σ n).charpoly =
      ∏ j ∈ Finset.range (n + 1), (tensorBlock σ j).charpoly := by
  induction n with
  | zero =>
    rw [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rfl
  | succ n ih =>
    calc
      (finiteAction σ (n + 1)).charpoly =
          (finiteAction σ n).charpoly * (tensorBlock σ (n + 1)).charpoly :=
        Matrix.charpoly_fromBlocks_zero₁₂ _ _ _
      _ = _ := by
        rw [ih]
        exact (Finset.prod_range_succ (fun j => (tensorBlock σ j).charpoly) (n + 1)).symm

/-- Reordering image words changes coupling entries, but cannot change
ANY finite characteristic polynomial in this hierarchy. -/
theorem finiteAction_charpoly_of_same_counts (σ τ : Substitution A)
    (h : ∀ a b, (σ b).count a = (τ b).count a) (n : ℕ) :
    (finiteAction σ n).charpoly = (finiteAction τ n).charpoly := by
  rw [finiteAction_charpoly, finiteAction_charpoly]
  have ht : ∀ j, tensorBlock σ j = tensorBlock τ j := by
    intro j
    funext u v
    simp only [tensorBlock, h]
  simp only [ht]

#print axioms finiteAction_coeff
#print axioms finiteAction_charpoly
#print axioms finiteAction_charpoly_of_same_counts

end Foundations.Substitutions.Dynamics.SubstitutionMagnus
