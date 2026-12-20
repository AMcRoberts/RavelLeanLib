/- Ravel Project, various models
The detector has a pole of strictly positive order on any family of
intermediate number fields. Its product cannot be absorbed into a finite
collection of exceptional Euler factors that are regular at one. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
open Filter Topology NumberField Finset
open scoped Classical
noncomputable section

theorem powers {I : Type} (s : Finset I) (w : I → ℤ) (z : ℂ) (nz : z ≠ 0) :
    (∏ i ∈ s, z ^ w i) = z ^ ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => rw [prod_insert h,sum_insert h,ih,zpow_add₀ nz]

variable {G : Type} [Group G] [Fintype G]
  (L : Subgroup G → Type) [∀ H, Field (L H)] [∀ H, NumberField (L H)] (x : G)

def zetaQuotient (s : ℝ) : ℂ :=
  ∏ T ∈ cuts x, dedekindZeta (L (meet T)) s ^ weight T

def leading : ℂ :=
  ∏ T ∈ cuts x, (dedekindZeta_residue (L (meet T)) : ℂ) ^ weight T

theorem leading_ne : leading L x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _))

theorem principal :
    Tendsto (fun s : ℝ => ((s:ℂ)-1) ^ (∑ T ∈ cuts x, weight T) * zetaQuotient L x s)
      (𝓝[>] 1) (𝓝 (leading L x)) := by
  have h : Tendsto
      (fun s : ℝ => ∏ T ∈ cuts x, (((s:ℂ)-1) * dedekindZeta (L (meet T)) s) ^ weight T)
      (𝓝[>] 1) (𝓝 (leading L x)) := by
    apply tendsto_finsetProd
    intro T _
    exact (tendsto_sub_one_mul_dedekindZeta_nhdsGT (L (meet T))).zpow₀ _
      (Or.inl (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero _)))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have nz : (s:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show 1 < s from hs).ne')
  simp only [mul_zpow,prod_mul_distrib,powers _ _ _ nz,zetaQuotient]

theorem no_finite_limit (c : ℂ) :
    ¬ Tendsto (zetaQuotient L x) (𝓝[>] 1) (𝓝 c) := by
  intro h
  let m := ∑ T ∈ cuts x, weight T
  have pos : 0 < m := mass_pos x
  have t : Tendsto (fun s : ℝ => (s:ℂ)-1) (𝓝[>] 1) (𝓝 0) := by
    have ht : ContinuousAt (fun s : ℝ => (s:ℂ)-1) 1 := by fun_prop
    simpa using ht.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  have van := (t.zpow₀ m (Or.inr pos.le)).mul h
  rw [zero_zpow _ pos.ne',zero_mul] at van
  exact leading_ne L x (tendsto_nhds_unique (principal L x) van)

theorem no_regular_correction (a : ℝ → ℂ) (ha : ContinuousAt a 1) :
    ¬ zetaQuotient L x =ᶠ[𝓝[>] 1] a := by
  intro e
  exact no_finite_limit L x (a 1) ((ha.tendsto.mono_left nhdsWithin_le_nhds).congr' e.symm)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.CyclicDetector
