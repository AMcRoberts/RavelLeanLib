import Foundations.Substitutions.WilsonTick.RavelForceTilt

/-! # Uniform Gaussian characteristic function for a Wilson force with arbitrary exterior data -/
namespace Foundations.Substitutions.WilsonTick.Force
open MeasureTheory YangMills Filter Topology Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}


private theorem increasing {H D : ℝ → ℝ} (der : ∀ t, HasDerivAt H (D t) t)
    (nn : ∀ t, 0 ≤ t → 0 ≤ D t) : H 0 ≤ H 1 := by
  have m : MonotoneOn H (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => (der t).differentiableAt.differentiableWithinAt)
    (fun t ht => (der t).deriv.symm ▸ nn t (interior_subset ht))
  exact m (a := 0) (b := 1) (show (0:ℝ) ≤ 0 from le_rfl) (show (0:ℝ) ≤ 1 from zero_le_one) zero_le_one

/-- Integrating the Gaussian factor exactly keeps the error uniform
even when the frequency grows with the mesh. -/
theorem comparison {H D : ℝ → ℝ} {k b : ℝ}
    (der : ∀ t, HasDerivAt H (D t) t)
    (bound : ∀ t : ℝ, 0 ≤ t → |D t+6*k*t*H t| ≤ 6*k*t*b) :
    |H 1 - Real.exp (-3*k) * H 0| ≤ (1 - Real.exp (-3*k))*b := by
  let G := fun t : ℝ => Real.exp (3*k*(t^2-1))
  have g (t : ℝ) : HasDerivAt G (G t*(6*k*t)) t := by
    have a := ((((hasDerivAt_id' t).pow 2).sub_const 1).const_mul (3*k)).exp
    unfold G
    convert a using 1 <;> first | rfl | (norm_num; ring)
  have upper (t : ℝ) :
      HasDerivAt (fun u => G u * (b-H u)) (G t * (6*k*t*b-(D t+6*k*t*H t))) t := by
    convert (g t).mul ((der t).const_sub b) using 1 <;> first | rfl | ring
  have lower (t : ℝ) :
      HasDerivAt (fun u => G u * (b+H u)) (G t * (6*k*t*b+(D t+6*k*t*H t))) t := by
    convert (g t).mul ((der t).const_add b) using 1 <;> first | rfl | ring
  have u := increasing upper (fun t ht =>
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (abs_le.mp (bound t ht)).2))
  have l := increasing lower (fun t ht =>
    mul_nonneg (Real.exp_pos _).le (by linarith only [(abs_le.mp (bound t ht)).1]))
  have one : G 1 = 1 := by simp [G]
  have zero : G 0 = Real.exp (-3*k) := by unfold G; congr 1; ring
  rw [one,zero] at u l
  rw [abs_le]
  constructor <;> linarith

theorem gaussian (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
    ∀ β : ℝ, 2 ≤ β → β ≤ l.val → ∀ (x : Site l) (i : Axis) (v : WilsonColor g),
    ∀ f d, Wave f d → ∀ F : Configuration g l → ℝ, Continuous F →
    (∀ U, |F U| ≤ 1) → (∀ u U, F (editLink (x,i) u U) = F U) →
      let μ := wilsonLaw g l β haar
      |(∫ U, f (score β x i v U) * F U ∂μ) -
       Real.exp (-3*‖v‖^2) * (f 0 * ∫ U, F U ∂μ)| ≤
        (1-Real.exp (-3*‖v‖^2)) * (K/β) := by
  obtain ⟨B,bp,cost⟩ := defect_budget haar
  refine ⟨B/6,by positivity,fun l h hl hh β hb fit x i v f d w F cf small fixed => ?_⟩
  intro μ
  have pos : 0 < β := by linarith
  let X := score β x i v
  let H := fun t => ∫ U, oscillator f X F t U ∂μ
  let D := fun t => ∫ U, X U * oscillator d X F t U ∂μ
  have der (t) : HasDerivAt H (D t) t := osc_derivative μ w (score_cont _ _ _ _) cf t
  have eq : H 0 = f 0 * ∫ U, F U ∂μ := by simp only [H,oscillator,zero_mul,integral_const_mul]
  rw [← eq]
  rw [show (∫ U, f (score β x i v U) * F U ∂μ) = H 1 by simp [H,oscillator,X]]
  apply comparison der
  intro t ht
  let Y := oscillator f X F t
  have cy : Continuous Y := osc_cont w.cont (score_cont _ _ _ _) cf _
  have sy (U) : |Y U| ≤ 1 := by
    unfold Y oscillator
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.small _)).trans (small U)
  have hd := (hessian_derivative (by omega) x i v).rate
  have exactd : D t + 6*‖v‖^2*t*H t =
      t * ∫ U, (6*‖v‖^2 - hessian x i v U)*Y U ∂μ := by
    have e : D t = -t * ∫ U, hessian x i v U * Y U ∂μ :=
      osc_ward haar (by omega) pos v w cf fixed t
    simp_rw [sub_mul (6*‖v‖^2) (hessian x i v _) (Y _)]
    have int : Integrable (fun U => hessian x i v U * Y U) μ := wilsonRealInt (hd.mul cy)
    rw [integral_sub (wilsonRealInt (cy.const_mul _)) int,
      integral_const_mul,e]
    change _ + 6*‖v‖^2*t*(∫ U, Y U ∂μ) = _
    ring
  rw [exactd,abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left (cost l h hl hh β hb fit x i v Y cy sy) ht).trans_eq (by ring)

end
end Foundations.Substitutions.WilsonTick.Force
#print axioms Foundations.Substitutions.WilsonTick.Force.gaussian
