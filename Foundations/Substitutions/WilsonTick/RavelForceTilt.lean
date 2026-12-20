import Foundations.Substitutions.WilsonTick.RavelForceLoss

/-! # Oscillatory Wilson insertions and the exact Ward evolution -/
namespace Foundations.Substitutions.WilsonTick.Force
open MeasureTheory YangMills Filter Topology Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}


structure Wave (f d : ℝ → ℝ) : Prop where
  first : ∀ x, HasDerivAt f (d x) x
  second : ∀ x, HasDerivAt d (-f x) x
  small : ∀ x, |f x| ≤ 1
  small' : ∀ x, |d x| ≤ 1

variable {f d : ℝ → ℝ}
theorem Wave.cont (w : Wave f d) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (w.first x).continuousAt

theorem Wave.cont' (w : Wave f d) : Continuous d :=
  continuous_iff_continuousAt.mpr fun x => (w.second x).continuousAt

theorem cos_wave : Wave Real.cos (fun x => -Real.sin x) :=
  ⟨Real.hasDerivAt_cos,fun x => (Real.hasDerivAt_sin x).neg,
    Real.abs_cos_le_one,fun x => by rw [abs_neg]; exact Real.abs_sin_le_one _⟩

theorem sin_wave : Wave Real.sin Real.cos :=
  ⟨Real.hasDerivAt_sin,Real.hasDerivAt_cos,Real.abs_sin_le_one,Real.abs_cos_le_one⟩

def score (β : ℝ) (x : Site l) (i : Axis) (v : WilsonColor g) (U : Configuration g l) :=
  Real.sqrt β * wilsonForce (x,i) v U

theorem score_cont (β : ℝ) (x : Site l) (i : Axis) (v : WilsonColor g) :
    Continuous (score β x i v) := (wilsonForce_derivative _ _).rate.const_mul _

def oscillator (f : ℝ → ℝ) (X F : Configuration g l → ℝ) (t : ℝ) (U : Configuration g l) :=
  f (t * X U) * F U

theorem osc_cont (cf : Continuous f) {X F : Configuration g l → ℝ}
    (cx : Continuous X) (cF : Continuous F) (t : ℝ) :
    Continuous (oscillator f X F t) := (cf.comp (cx.const_mul t)).mul cF

theorem osc_derivative (μ : Measure (Configuration g l)) [IsFiniteMeasure μ]
    (w : Wave f d) {X F : Configuration g l → ℝ} (cx : Continuous X) (cF : Continuous F)
    (t : ℝ) :
    HasDerivAt (fun s => ∫ U, oscillator f X F s U ∂μ)
      (∫ U, X U * oscillator d X F t U ∂μ) t := by
  let D := fun s U => X U * oscillator d X F s U
  have der (U) (s : ℝ) : HasDerivAt (fun r => oscillator f X F r U) (D s U) s := by
    have a := ((w.first (s*X U)).comp s ((hasDerivAt_id' s).mul_const (X U))).mul_const (F U)
    unfold D oscillator
    convert a using 1 <;> first | rfl | ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := oscillator f X F) (F' := D) (bound := fun U => |X U| * |F U|)
    (Filter.univ_mem : Set.univ ∈ 𝓝 t)
    (Eventually.of_forall fun s => (osc_cont w.cont cx cF s).aestronglyMeasurable)
    (wilsonRealInt (osc_cont w.cont cx cF t))
    (cx.mul (osc_cont w.cont' cx cF t)).aestronglyMeasurable
    (Eventually.of_forall fun U s _ => by
      simp only [D,oscillator,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (abs_nonneg _) (w.small' _)) (abs_nonneg _))
    (wilsonRealInt (cx.abs.mul cF.abs)) (Eventually.of_forall fun U s _ => der U s)).2

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
  {β : ℝ} {x : Site l} {i : Axis} {F : Configuration g l → ℝ}

theorem osc_ward (hl : 2 ≤ l.val) (hb : 0 < β) (v : WilsonColor g) (w : Wave f d)
    (cF : Continuous F) (fixed : ∀ u U, F (editLink (x,i) u U) = F U) (t : ℝ) :
    let X := score β x i v
    let μ := wilsonLaw g l β haar
    (∫ U, X U * oscillator d X F t U ∂μ) =
      -t * ∫ U, hessian x i v U * oscillator f X F t U ∂μ := by
  intro X μ
  let H := hessian x i v
  have cx := score_cont β x i v
  have hd := hessian_derivative hl x i v
  have der : LinkDerivative (x,i) v (oscillator d X F t)
      (fun U => (-t*Real.sqrt β) * (H U * oscillator f X F t U)) := by
    refine ⟨osc_cont w.cont' cx cF t, (hd.rate.mul (osc_cont w.cont cx cF t)).const_mul _,?_⟩
    intro U s
    have z := (((w.second (t*X (linkFlow (x,i) v s U))).comp s
      (((hd.along U s).const_mul (Real.sqrt β)).const_mul t)).mul
        ((linkDerivative_away (v := v) (e := (x,i)) cF fixed).along U s))
    unfold X score at z
    unfold H oscillator X score
    convert z using 1 <;> first | rfl | ring
  have a := wilson_ward haar β der
  rw [integral_const_mul] at a
  change _ = -t * (∫ U, H U * oscillator f X F t U ∂μ)
  have eq : (∫ U, X U * oscillator d X F t U ∂μ) =
      Real.sqrt β * ∫ U, wilsonForce (x,i) v U * oscillator d X F t U ∂μ := by
    simp only [X,score,mul_assoc,integral_const_mul]
  rw [eq]
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr hb).ne'
  rw [← mul_assoc,← sq,Real.sq_sqrt hb.le]
  exact a.symm.trans (by ring)

end
end Foundations.Substitutions.WilsonTick.Force
