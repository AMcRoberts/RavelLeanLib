import Foundations.WordSubstitution

/-! Uniqueness of the Perron ray from literal source-word primitivity.
The argument is a finite ratio minimum and zero propagation through the
ORIGINAL substitution, not an appeal to an outside Perron theorem. -/
namespace Foundations.Substitutions

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem nonnegative_eigen_zero_predecessor (σ : Foundations.WordSubstitution.Substitution A)
    (lam : ℝ) (u : A → ℝ) (nonnegative : ∀ a, 0 ≤ u a)
    (eigen : ∀ b, ∑ a, ((σ a).count b : ℝ)*u a = lam*u b)
    {a b : A} (member : b ∈ σ a) (zero : u b = 0) : u a = 0 := by
  have hs : (∑ a, ((σ a).count b : ℝ)*u a) = 0 := by rw [eigen, zero, mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a (_ : a ∈ (Finset.univ : Finset A)) => mul_nonneg (Nat.cast_nonneg _) (nonnegative a))).mp hs
  have hc : 0 < ((σ a).count b : ℝ) := by exact_mod_cast List.count_pos_iff.mpr member
  exact (mul_eq_zero.mp (hz a (Finset.mem_univ a))).resolve_left hc.ne'

theorem eigen_zero_source_ancestor (σ : Foundations.WordSubstitution.Substitution A)
    (lam : ℝ) (u : A → ℝ) (nonnegative : ∀ a, 0 ≤ u a)
    (eigen : ∀ b, ∑ a, ((σ a).count b : ℝ)*u a = lam*u b) :
    ∀ (k : ℕ) (a b : A), b ∈ Foundations.WordSubstitution.substituteIterate σ k a →
      u b = 0 → u a = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b hb hz
    have he : b = a := by simpa using hb
    simpa [he] using hz
  | succ k ih =>
    intro a b hb hz
    change b ∈ (Foundations.WordSubstitution.substituteIterate σ k a).flatMap σ at hb
    obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
    exact ih a c hc (nonnegative_eigen_zero_predecessor σ lam u nonnegative eigen hbc hz)

theorem right_eigen_parallel_of_primitive [Nonempty A]
    (σ : Foundations.WordSubstitution.Substitution A)
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate σ k a)
    (lam : ℝ) (ω : A → ℝ) (positive : ∀ a, 0 < ω a)
    (eigenω : ∀ b, ∑ a, ((σ a).count b : ℝ)*ω a = lam*ω b)
    (t : A → ℝ) (eigent : ∀ b, ∑ a, ((σ a).count b : ℝ)*t a = lam*t b) :
    ∃ c : ℝ, ∀ a, t a = c*ω a := by
  classical
  obtain ⟨b, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun a => t a/ω a) Finset.univ_nonempty
  let c := t b/ω b
  let u := fun a => t a-c*ω a
  have hnonnegative (a : A) : 0 ≤ u a := by
    have hm := hmin a (Finset.mem_univ a)
    have he : c*ω a ≤ t a := (le_div_iff₀ (positive a)).mp hm
    exact sub_nonneg.mpr he
  have hz : u b = 0 := by
    dsimp only [u, c]
    rw [div_mul_cancel₀ _ (positive b).ne', sub_self]
  have heigen (b' : A) : ∑ a, ((σ a).count b' : ℝ)*u a = lam*u b' := by
    have he : (∑ a, ((σ a).count b' : ℝ)*u a) =
        (∑ a, ((σ a).count b' : ℝ)*t a) - c*(∑ a, ((σ a).count b' : ℝ)*ω a) := by
      simp only [u, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [he, eigent, eigenω]
    dsimp only [u]
    ring
  obtain ⟨k, hk⟩ := primitive
  refine ⟨c, ?_⟩
  intro a
  have ha := eigen_zero_source_ancestor σ lam u hnonnegative heigen k a b (hk a b) hz
  exact sub_eq_zero.mp ha

end Foundations.Substitutions
