/- Ravel Project, various models
A recurrent bounded target suffices, including at p=2. If the rank
fails, the successive depths eventually escape every finite list. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.QuotientReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison Filter
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois)

theorem span_of_returns (sc : scalarGeometry A) (M : ℕ)
    (r : ∀ k, ∃ n ≥ k, ∃ m ≤ M, geometricReturn A b H n m) : spinSpan A b H = ⊤ := by
  have unit (i j : Index) : Matrix.single i j (1 : ℚ_[p]) ∈ spinSpan A b H := by
    let X := Matrix.single i j (1 : ℤ_[p])
    have h := compatible_limit A b H (((p : ℤ_[p])^M) • X) (fun k => by
      obtain ⟨n,kn,m,mm,link⟩ := r k
      exact return_at_depth A b H sc link kn mm X)
    have eq : (((p : ℤ_[p])^M) • X).map (algebraMap ℤ_[p] ℚ_[p]) =
        ((p : ℚ_[p])^M) • Matrix.single i j 1 := by
      ext a c
      by_cases h₁ : i = a <;> by_cases h₂ : j = c <;> simp [X,h₁,h₂]
    rw [eq] at h
    have nz : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa only [inv_smul_smul₀ (pow_ne_zero M nz)] using
      (spinSpan A b H).smul_mem (((p : ℚ_[p])^M)⁻¹) h
  apply top_unique
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro j _
  simpa [Matrix.smul_single] using (spinSpan A b H).smul_mem (X i j) (unit i j)

theorem return_or_escape (sc : scalarGeometry A) :
    (∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0) ∨
    ∀ M : ℕ, ∀ᶠ n in atTop, ∀ m ≤ M, ¬ geometricReturn A b H n m := by
  classical
  by_cases full : spinSpan A b H = ⊤
  · have h := select_words _ full
    rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at h
    exact Or.inl h
  refine Or.inr fun M => ?_
  by_contra fail
  apply full
  apply span_of_returns A b H sc M
  simp only [eventually_atTop] at fail
  push Not at fail
  exact fail

theorem separated_depths (sc : scalarGeometry A)
    (bad : ¬ ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j, i < j → ¬ geometricReturn A b H (s j) (s i) := by
  have esc := (return_or_escape A b H sc).resolve_left bad
  have step (M : ℕ) : ∃ n > M, ∀ m ≤ M, ¬ geometricReturn A b H n m :=
    ((eventually_gt_atTop M).and (esc M)).exists
  choose jump inc avoid using step
  let s (k : ℕ) := jump^[k] 0
  have succ (k : ℕ) : s (k+1) = jump (s k) := Function.iterate_succ_apply' jump k 0
  have mono : StrictMono s := strictMono_nat_of_lt_succ fun k => by rw [succ]; exact inc _
  refine ⟨s,mono,?_⟩
  rintro i (_|j) h
  · omega
  rw [succ]
  exact avoid _ _ (mono.monotone (by omega : i ≤ j))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
