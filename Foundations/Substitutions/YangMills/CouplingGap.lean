import Foundations.Substitutions.YangMills.SpectralFromDecay
import Foundations.Substitutions.YangMills.TwoSheet

/-! A coupling of two copies that loses unmatched weight at rate `κ` gives a gap for the time step.

The weight may be as large as the volume; only the rate enters the gap. -/

namespace Foundations.Substitutions.YangMills

open MeasureTheory ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Functions of the field as states: bounded functions give bounded vectors, and the time step acts as given. -/
structure Represents (M : Kernel X X) (T : H →L[ℂ] H) (J : (X → ℝ) → H) : Prop where
  norm_le : ∀ g c, (∀ x, |g x| ≤ c) → ‖J g‖ ≤ c
  step : ∀ g B, Measurable g → (∀ x, |g x| ≤ B) → T (J g) = J (evolve M g)

theorem coupling_gap {M : Kernel X X} [IsMarkovKernel M] {Γ : Kernel (X×X) (X×X)} [IsMarkovKernel Γ] (c : Couples M Γ)
    {T : H →L[ℂ] H} (sa : IsSelfAdjoint T) {J : (X → ℝ) → H} (rep : Represents M T J)
    (π : Measure X) [IsProbabilityMeasure π]
    (stationary : ∀ g B, Measurable g → (∀ x, |g x| ≤ B) → ∫ x, evolve M g x ∂π = ∫ x, g x ∂π)
    {w : X×X → ℝ} {κ W : ℝ} (κ0 : 0 ≤ κ) (w0 : ∀ p, w p ≤ W) (wm : ∀ p, Integrable w (Γ p))
    (shrink : ∀ p, ∫ q, w q ∂(Γ p) ≤ κ*w p)
    {f : X → ℝ} (meas : Measurable f) {B A : ℝ} (A0 : 0 ≤ A) (bound : ∀ x, |f x| ≤ B)
    (control : ∀ x y, |f x - f y| ≤ A*w (x,y)) (mean : ∫ x, f x ∂π = 0) :
    J f ∈ decaying T κ ∧ ‖T (J f)‖ ≤ κ*‖J f‖ := by
  have iter (k : ℕ) := unmatched_decay c κ0 wm shrink meas A0 bound control k
  have zero (k : ℕ) : ∫ x, (evolve M)^[k] f x ∂π = 0 := by
    induction k with
    | zero => exact mean
    | succ k ih =>
      rw [Function.iterate_succ_apply',stationary _ B (iter k).1 (iter k).2.1,ih]
  have small (k : ℕ) (x : X) : |(evolve M)^[k] f x| ≤ A*W*κ^k := by
    have i := integrable_bounded π (iter k).1 (iter k).2.1
    have e : (evolve M)^[k] f x = ∫ y, ((evolve M)^[k] f x - (evolve M)^[k] f y) ∂π := by
      rw [integral_sub (integrable_const _) i,zero k]
      simp
    rw [e]
    have b : ∀ y, ‖(evolve M)^[k] f x - (evolve M)^[k] f y‖ ≤ A*W*κ^k := fun y => by
      refine ((iter k).2.2 x y).trans ?_
      calc A*κ^k*w (x,y) ≤ A*κ^k*W := mul_le_mul_of_nonneg_left (w0 _) (mul_nonneg A0 (pow_nonneg κ0 k))
        _ = _ := by ring
    have := norm_integral_le_of_norm_le_const (μ := π) (Filter.Eventually.of_forall b)
    simpa using this
  have power (k : ℕ) : (T^k) (J f) = J ((evolve M)^[k] f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : (T^(k+1)) (J f) = T ((T^k) (J f)) := by rw [pow_succ']; rfl
      rw [e,ih,rep.step _ B (iter k).1 (iter k).2.1,Function.iterate_succ_apply']
  have decay (k : ℕ) : ‖(T^k) (J f)‖ ≤ A*W*κ^k := by
    rw [power]
    exact rep.norm_le _ _ (small k)
  exact ⟨⟨A*W,decay⟩,contraction_of_decay sa κ0 decay⟩

/-- Connected correlations are correlations of differences between two independent copies. -/
theorem connected_two_copies (μ : Measure X) [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ p, (f p.1 - f p.2)*(g p.1 - g p.2) ∂(μ.prod μ) = 2*(∫ x, f x * g x ∂μ - (∫ x, f x ∂μ)*(∫ x, g x ∂μ)) := by
  have a₁ : Integrable (fun p : X×X => f p.1 * g p.1) (μ.prod μ) := hfg.comp_fst μ
  have a₂ : Integrable (fun p : X×X => f p.2 * g p.2) (μ.prod μ) := hfg.comp_snd μ
  have b₁ : Integrable (fun p : X×X => f p.1 * g p.2) (μ.prod μ) := hf.mul_prod hg
  have b₂ : Integrable (fun p : X×X => g p.1 * f p.2) (μ.prod μ) := hg.mul_prod hf
  have e : (fun p : X×X => (f p.1 - f p.2)*(g p.1 - g p.2)) =
      fun p => ((f p.1 * g p.1 + f p.2 * g p.2) - f p.1 * g p.2) - g p.1 * f p.2 := by
    funext p
    ring
  have i₁ : Integrable (fun p : X×X => f p.1 * g p.1 + f p.2 * g p.2) (μ.prod μ) := a₁.add a₂
  have i₂ : Integrable (fun p : X×X => (f p.1 * g p.1 + f p.2 * g p.2) - f p.1 * g p.2) (μ.prod μ) := i₁.sub b₁
  rw [e,integral_sub i₂ b₂,integral_sub i₁ b₁,integral_add a₁ a₂,integral_prod_mul,integral_prod_mul]
  have c₁ : ∫ p : X×X, f p.1 * g p.1 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    have := integral_fun_fst (μ := μ) (ν := μ) (fun x => f x * g x)
    simpa using this
  have c₂ : ∫ p : X×X, f p.2 * g p.2 ∂(μ.prod μ) = ∫ x, f x * g x ∂μ := by
    have := integral_fun_snd (μ := μ) (ν := μ) (fun x => f x * g x)
    simpa using this
  rw [c₁,c₂]
  ring

end Foundations.Substitutions.YangMills
