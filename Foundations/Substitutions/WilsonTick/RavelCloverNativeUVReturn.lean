import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVDilate

/-! # Exact elimination on three normalized Wilson cuts before taking the limit -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


open scoped InnerProductSpace ENNReal
variable {μ : Measure ℝ}


variable {N p : ℕ → ℕ} {r : ℕ → ℝ}

def cutRead (r : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (u n i : ℕ) :=
  f n i - weightRatio (r i) u * f (n+u) i

def determinant (r : ℝ) := weightRatio r 1 ^ 2 - weightRatio r 2

theorem eliminate (r : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (n i : ℕ) :
    determinant (r i) * f n i =
      weightRatio (r i) 1 ^ 2 * cutRead r f 2 n i -
        weightRatio (r i) 2 * (cutRead r f 1 n i +
          weightRatio (r i) 1 * cutRead r f 1 (n+1) i) := by
  unfold determinant cutRead
  rw [show n+1+1=n+2 by omega]
  ring

theorem determinant_limit (run : Run g slope N p r) :
    Tendsto (fun i => determinant (r i)) atTop (𝓝 5936) := by
  have h := ((leg_limit run 1).pow 2).sub (leg_limit run 2)
  norm_num at h
  exact h

theorem finite_recovery (run : Run g slope N p r) :
    ∀ᶠ i in atTop, ∀ (f : ℕ → ℕ → ℝ) (n : ℕ) (ε : ℝ),
      |cutRead r f 1 n i| ≤ ε → |cutRead r f 1 (n+1) i| ≤ ε →
      |cutRead r f 2 n i| ≤ ε → |f n i| ≤ 10*ε := by
  have bound := ((leg_limit run 1).pow 2).add
    ((leg_limit run 2).mul ((leg_limit run 1).const_add 1))
  norm_num at bound
  have pos := (determinant_limit run).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 5936))
  have cmp := bound.eventually_lt ((determinant_limit run).const_mul 10) (by norm_num)
  filter_upwards [pos,cmp] with i dp h f n ε a b c
  let u := weightRatio (r i) 1
  let v := weightRatio (r i) 2
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have vn : 0 ≤ v := Real.sqrt_nonneg _
  have ep := (abs_nonneg _).trans a
  change u^2+v*(1+u) < 10*determinant (r i) at h
  apply le_of_mul_le_mul_left _ dp
  rw [← abs_of_pos dp,← abs_mul,eliminate]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg vn,abs_of_pos dp]
  have e := (abs_add_le (cutRead r f 1 n i) (u*cutRead r f 1 (n+1) i))
  rw [abs_mul,abs_of_nonneg un] at e
  have q := e.trans (add_le_add a (mul_le_mul_of_nonneg_left b un))
  exact (add_le_add (mul_le_mul_of_nonneg_left c (sq_nonneg u))
    (mul_le_mul_of_nonneg_left q vn)).trans (by linarith only [mul_le_mul_of_nonneg_right h.le ep])

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
