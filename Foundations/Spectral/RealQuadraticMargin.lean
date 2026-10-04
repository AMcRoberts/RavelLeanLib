import Foundations.Spectral.RationalMatrixPerturbation

namespace Foundations.Spectral.RationalLyapunov

open Matrix
open scoped BigOperators

theorem realSquareNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    realSquareNorm (c • v) = c^2 * realSquareNorm v := by
  simp [realSquareNorm,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem realMatrixEnergy_smul {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (v : Fin n → ℝ) : realMatrixEnergy H (c • v) = c^2*realMatrixEnergy H v := by
  simp [realMatrixEnergy,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem realSquareNorm_pos {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < realSquareNorm v := by
  classical
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i,hi⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg (v j)) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩

/-- Strict positivity of a finite real quadratic form gives a uniform
positive margin. Compactness is used only on the classical proof side. -/
theorem real_quadratic_positive_margin {n : ℕ} (hn : 0 < n)
    (H : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < realMatrixEnergy H v) :
    ∃ e : ℝ, 0 < e ∧ ∀ v, e*realSquareNorm v ≤ realMatrixEnergy H v := by
  classical
  let S := {v : Fin n → ℝ | realSquareNorm v = 1}
  have hc : IsClosed S := by
    apply isClosed_eq
    · unfold realSquareNorm; fun_prop
    · fun_prop
  have hsub : S ⊆ Set.Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
    intro v hv
    constructor <;> intro i
    all_goals
      have hi : (v i)^2 ≤ realSquareNorm v :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      change realSquareNorm v = 1 at hv
      nlinarith
  have hk : IsCompact S := isCompact_Icc.of_isClosed_subset hc hsub
  have hs : S.Nonempty := by
    refine ⟨Pi.single (⟨0,hn⟩ : Fin n) 1,?_⟩
    simp [S,realSquareNorm,Pi.single_apply]
  have hcont : Continuous (realMatrixEnergy H) := by unfold realMatrixEnergy Matrix.mulVec dotProduct;fun_prop
  obtain ⟨w,hw,hmin⟩ := hk.exists_isMinOn hs hcont.continuousOn
  have hwne : w ≠ 0 := by
    intro he
    have : realSquareNorm w = 1 := hw
    simpa [he,realSquareNorm] using this
  refine ⟨realMatrixEnergy H w,hpos w hwne,?_⟩
  intro v
  by_cases hv : v = 0
  · subst v; simp [realMatrixEnergy,realSquareNorm]
  have hvpos := realSquareNorm_pos v hv
  let t := Real.sqrt (realSquareNorm v)
  have ht : 0 < t := Real.sqrt_pos.mpr hvpos
  have ht2 : t^2 = realSquareNorm v := Real.sq_sqrt hvpos.le
  have hnrm : realSquareNorm (t⁻¹ • v) = 1 := by
    rw [realSquareNorm_smul,← ht2]
    field_simp
  have hbound := hmin hnrm
  change realMatrixEnergy H w ≤ realMatrixEnergy H (t⁻¹ • v) at hbound
  rw [realMatrixEnergy_smul] at hbound
  have hm := mul_le_mul_of_nonneg_right hbound (sq_nonneg t)
  have hid : (t⁻¹)^2 * realMatrixEnergy H v * t^2 = realMatrixEnergy H v := by
    field_simp
  rw [hid,ht2] at hm
  exact hm

end Foundations.Spectral.RationalLyapunov
