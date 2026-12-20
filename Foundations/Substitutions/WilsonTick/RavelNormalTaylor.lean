import Foundations.Substitutions.WilsonTick.RavelPairReflection

/-! # Exact normal expansion at a reflection plane -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ContDiff Interval
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalD (f : E → ℂ) (v : E) : ℕ → E → ℂ
  | 0 => f
  | k+1 => fun x => fderiv ℝ (normalD f v k) x v

variable {f : E → ℂ} (v : E)

theorem normalD_smooth (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ContDiff ℝ ∞ (normalD f v k) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [normalD]
    exact (ih.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

theorem line_derivatives (hf : ContDiff ℝ ∞ f) (x : E) (d : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s : ℝ => f (x + (s*d) • v)) =
      fun s => (d^k) • normalD f v k (x+(s*d) • v) := by
  induction k with
  | zero => simp [normalD]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    have a : HasDerivAt (fun u : ℝ => x + (u*d) • v) (d • v) s := by
      simpa using ((((hasDerivAt_id' s).mul_const d).smul_const v).const_add x)
    have b := ((normalD_smooth v hf k).differentiable (by simp)
      (x+(s*d) • v)).hasFDerivAt
    have h := ((b.comp_hasDerivAt s a).const_smul (d^k)).deriv
    simp only [Function.comp_def,map_smul,smul_smul,pow_succ,normalD] at h ⊢
    exact h

def normalRest (f : E → ℂ) (v : E) (x : E) (d : ℝ) :=
  ∫ s in (0:ℝ)..1, ((1-s)^7 / (Nat.factorial 7 : ℝ)) •
    normalD f v 8 (x + (s*d) • v)

theorem normalRest_cont (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : E × ℝ => normalRest f v p.1 p.2) := by
  have h := (normalD_smooth v hf 8).continuous
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

def normalTerm (f : E → ℂ) (v x : E) (d : ℝ) (k : ℕ) :=
  (Nat.factorial k : ℝ)⁻¹ • (d ^ k • normalD f v k x)

theorem normal_expansion (hf : ContDiff ℝ ∞ f) (x : E) (d : ℝ) :
    f (x + d • v) =
      (∑ k ∈ Finset.range 8, normalTerm f v x d k) + d^8 • normalRest f v x d := by
  let F := fun s : ℝ => f (x+(s*d) • v)
  have c : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have fin (k : ℕ) : ContDiff ℝ k F := c.of_le (WithTop.coe_le_coe.mpr (le_top (a := (k : ℕ∞))))
  have u := uniqueDiffOn_uIcc (show (0:ℝ) ≠ 1 by norm_num)
  have a (k : ℕ) (s : ℝ) (hs : s ∈ uIcc (0:ℝ) 1) :
      iteratedDerivWithin k F (uIcc 0 1) s = d^k • normalD f v k (x+(s*d) • v) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv u (fin k).contDiffAt hs]
    exact congrFun (line_derivatives v hf x d k) s
  have h := taylor_integral_remainder (x₀ := (0:ℝ)) (x := 1) (n := 7)
    (fin (7+1)).contDiffOn
  rw [taylor_within_apply] at h
  have e : F 1 = f (x+d • v) := by simp [F]
  rw [e,sub_eq_iff_eq_add] at h
  rw [h,add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [a i 0 left_mem_uIcc]
    simp [normalTerm]
  · unfold normalRest
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [a _ t ht,smul_comm]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.normal_expansion
