import Mathlib
import Foundations.WordSubstitution
import Foundations.Pisot
import Foundations.RauzySubstitutionCombinatorics

namespace Foundations.Spectral

open Foundations.Pisot Foundations.WordSubstitution
open Foundations.RauzySubstitutionCombinatorics (strongCoincidence)

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## §2. Perron splitting data -/

structure PerronData (σ : Substitution A) where
  lam : ℝ
  lam_gt_one : 1 < lam
  omega : A → ℝ
  omega_pos : ∀ a, 0 < omega a
  omega_dual : A → ℝ
  omega_dual_pos : ∀ a, 0 < omega_dual a
  eigen_omega : ∀ i, ∑ j, ((incidenceMatrix σ i j : ℝ)) * omega j = lam * omega i
  eigen_omega_dual : ∀ j, ∑ i, ((incidenceMatrix σ i j : ℝ)) * omega_dual i
    = lam * omega_dual j
  omega_unit : ∑ a, (omega a) ^ 2 = 1
  pairing_one : ∑ a, omega a * omega_dual a = 1

/-- The unstable projection `pru(x) = ⟪x, ω*⟫ · ω` (paper's `§2`, unnumbered
display right after "Set `Eu = lin(ω)`..."). -/
def PerronData.pru {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) : A → ℝ :=
  fun a => (∑ b, x b * P.omega_dual b) * P.omega a

/-- The stable projection along `Eu`: `prs = id - pru`. -/
def PerronData.prs {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) : A → ℝ :=
  fun a => x a - P.pru x a

/-- `pru` is idempotent: a genuinely small, genuinely provable fact from the
normalization `⟪ω,ω*⟫ = 1`, with no additional hypothesis. -/
theorem PerronData.pru_idem {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.pru (P.pru x) = P.pru x := by
  funext a
  simp only [PerronData.pru]
  have hsum : ∑ b, (∑ c, x c * P.omega_dual c) * P.omega b * P.omega_dual b
      = (∑ c, x c * P.omega_dual c) * ∑ b, P.omega b * P.omega_dual b := by
    rw [Finset.mul_sum]
    congr 1
    funext b
    ring
  rw [hsum, P.pairing_one, mul_one]

/-- `x - pru x` lands in the kernel of `pru` (the paper's "`prs` is the
complementary projection along `Eu`"). -/
theorem PerronData.pru_prs {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) :
    P.pru (P.prs x) = fun _ => (0 : ℝ) := by
  funext a
  simp only [PerronData.prs, PerronData.pru]
  have : ∑ b, (x b - (∑ c, x c * P.omega_dual c) * P.omega b) * P.omega_dual b = 0 := by
    have hsplit : ∑ b, (x b - (∑ c, x c * P.omega_dual c) * P.omega b) * P.omega_dual b
        = (∑ b, x b * P.omega_dual b)
          - (∑ c, x c * P.omega_dual c) * ∑ b, P.omega b * P.omega_dual b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      funext b
      ring
    rw [hsplit, P.pairing_one, mul_one, sub_self]
  rw [this, zero_mul]



end Foundations.Spectral
