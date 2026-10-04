import Mathlib

/-!
# The spectral Stein energy (classical completeness side)

The scalar identities do not require conjugate pairs to be selected:
each complex functional contributes its real norm square. Invertibility
of the complete family of functionals supplies strict positivity.
Application to the companion's root evaluation basis is a separate step.
-/

namespace Foundations.Spectral.RationalLyapunov

open scoped BigOperators

noncomputable def spectralSteinWeight (z : ℂ) : ℝ := 1/(1-Complex.normSq z)

noncomputable def spectralSteinEnergy {n : ℕ} (z : Fin n → ℂ)
    (L : Fin n → (Fin n → ℝ) → ℂ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, spectralSteinWeight (z i) * Complex.normSq (L i v)

theorem spectralSteinWeight_identity (z : ℂ) (hz : Complex.normSq z ≠ 1) :
    spectralSteinWeight z * (1-Complex.normSq z) = 1 := by
  unfold spectralSteinWeight
  exact div_mul_cancel₀ 1 (sub_ne_zero.mpr (Ne.symm hz))

theorem spectralSteinWeight_positive_of_contracting (z : ℂ) (hz : ‖z‖ < 1) :
    0 < spectralSteinWeight z := by
  have hn := norm_nonneg z
  have hs : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  unfold spectralSteinWeight
  positivity

theorem spectralSteinWeight_principal (beta : ℝ) :
    spectralSteinWeight (beta : ℂ) = -1/(beta^2-1) := by
  unfold spectralSteinWeight
  simp only [Complex.normSq_ofReal]
  rw [show 1-beta*beta = -(beta^2-1) by ring,div_neg]
  ring

theorem spectralSteinEnergy_defect {n : ℕ} (z : Fin n → ℂ)
    (L : Fin n → (Fin n → ℝ) → ℂ) (T : (Fin n → ℝ) → (Fin n → ℝ))
    (hz : ∀ i, Complex.normSq (z i) ≠ 1)
    (hL : ∀ i v, L i (T v) = z i * L i v) (v : Fin n → ℝ) :
    spectralSteinEnergy z L v - spectralSteinEnergy z L (T v) =
      ∑ i, Complex.normSq (L i v) := by
  unfold spectralSteinEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hL,Complex.normSq_mul]
  have h := spectralSteinWeight_identity (z i) (hz i)
  calc
    _ = (spectralSteinWeight (z i)*(1-Complex.normSq (z i))) * Complex.normSq (L i v) := by ring
    _ = _ := by rw [h,one_mul]

theorem spectral_defect_positive {n : ℕ}
    (L : Fin n → (Fin n → ℝ) → ℂ)
    (hzero : ∀ i, L i 0 = 0)
    (hinj : Function.Injective (fun v => fun i => L i v))
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, Complex.normSq (L i v) := by
  classical
  have hex : ∃ i, L i v ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    apply hinj
    funext i
    change L i v = L i 0
    rw [h,hzero]
  obtain ⟨i,hi⟩ := hex
  apply Finset.sum_pos'
  · intro j hj
    exact Complex.normSq_nonneg _
  · exact ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩

/-- A single positive principal correction makes every spectral weight
positive. The unstable weight need not be nonnegative by itself. -/
theorem spectralSteinEnergy_augmented_positive {n : ℕ} (z : Fin n → ℂ)
    (L : Fin n → (Fin n → ℝ) → ℂ) (principal : Fin n) (tau : ℝ)
    (hstable : ∀ i, i ≠ principal → 0 < spectralSteinWeight (z i))
    (hprincipal : 0 < spectralSteinWeight (z principal) + tau)
    (hzero : ∀ i, L i 0 = 0)
    (hinj : Function.Injective (fun v => fun i => L i v))
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < spectralSteinEnergy z L v + tau*Complex.normSq (L principal v) := by
  classical
  let w := fun i => spectralSteinWeight (z i) + if i = principal then tau else 0
  have hw : ∀ i, 0 < w i := by
    intro i
    by_cases hi : i = principal
    · subst i; simpa [w] using hprincipal
    · simpa [w,hi] using hstable i hi
  have hex : ∃ i, 0 < Complex.normSq (L i v) := by
    have hp := spectral_defect_positive L hzero hinj v hv
    by_contra h
    push Not at h
    have hh := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => h i)
    linarith
  have hp : 0 < ∑ i, w i * Complex.normSq (L i v) := by
    apply Finset.sum_pos'
    · intro i hi
      exact mul_nonneg (hw i).le (Complex.normSq_nonneg _)
    · obtain ⟨i,hi⟩ := hex
      exact ⟨i,Finset.mem_univ i,mul_pos (hw i) hi⟩
  have he : (∑ i, w i * Complex.normSq (L i v)) =
      spectralSteinEnergy z L v + tau*Complex.normSq (L principal v) := by
    simp [w,spectralSteinEnergy,add_mul,Finset.sum_add_distrib]
  rwa [he] at hp

end Foundations.Spectral.RationalLyapunov
