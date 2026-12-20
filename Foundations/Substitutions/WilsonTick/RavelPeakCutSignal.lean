import Foundations.Substitutions.WilsonTick.RavelMovingCut

/-! # Nonzero crossing signal throughout a resolved change of units -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {ρ : Measure ℝ}

def retainedSquare (t : ℝ) := t^8 * (Real.exp (-12*t) * (1-Real.exp (-4*t))^2 / 2)

theorem retainedSquare_pos {t : ℝ} (ht : 0 < t) : 0 < retainedSquare t := by
  have a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -4*t < 0))
  unfold retainedSquare
  positivity

theorem TraceTouch.retained (h : TraceTouch ρ) {t : ℝ} (ht : 0 < t) :
    retainedSquare t ≤ t^8 * localSquare (energyRead ρ) t := by
  let K := fun E => Real.exp (-t*E) * (1-Real.exp (-t*E))^2
  let B := Real.exp (-12*t) * (1-Real.exp (-4*t))^2
  have b : 0 ≤ B := by unfold B; positivity
  have f (E : ℝ) : K E =
      Real.exp (-t*E) - 2*Real.exp (-(2*t)*E) + Real.exp (-(3*t)*E) := by
    have u : Real.exp (-(2*t)*E) = Real.exp (-t*E)^2 := by
      rw [sq,← Real.exp_add]; congr 1; ring
    have v : Real.exp (-(3*t)*E) = Real.exp (-t*E)^3 := by
      rw [pow_succ,← u,← Real.exp_add]; congr 1; ring
    unfold K
    rw [u,v]
    ring
  have a := energyRead_integrable h.cut ht
  have d := (energyRead_integrable h.cut (by positivity : 0 < 2*t)).const_mul 2
  have c := energyRead_integrable h.cut (by positivity : 0 < 3*t)
  have ab : Integrable (fun E => Real.exp (-t*E) - 2*Real.exp (-(2*t)*E)) ρ := a.sub d
  have hi : Integrable K ρ := (ab.add c).congr (Eventually.of_forall fun E => (f E).symm)
  have eq : localSquare (energyRead ρ) t = ∫ E, K E ∂ρ := by
    simp_rw [f]
    rw [integral_add ab c,integral_sub a d,integral_const_mul]
    unfold localSquare cutReturn energyRead
    ring
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht.le 8)
  have lo : B * (∫ E in Icc (4:ℝ) 12, Real.exp (-E) ∂ρ) ≤ ∫ E, K E ∂ρ := by
    rw [← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := Icc (4:ℝ) 12) hi
      (Eventually.of_forall fun E => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    apply setIntegral_mono_on (h.integrable_one.integrableOn.const_mul _) hi.integrableOn measurableSet_Icc
    intro E he
    unfold B K
    rw [mul_right_comm,← Real.exp_add]
    have x : -12*t + -E ≤ -t*E := by nlinarith [he.1,he.2]
    have y : -t*E ≤ -4*t := by nlinarith [he.1]
    exact mul_le_mul (Real.exp_le_exp.mpr x)
      (pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
        (sub_le_sub_left (Real.exp_le_exp.mpr y) 1) 2) (sq_nonneg _) (Real.exp_pos _).le
  change B/2 ≤ _
  linarith [mul_le_mul_of_nonneg_left h.middle_mass b]

theorem wilson_cut_modes (hg : g.IsSimple) (hs : 0 < slope) :
    DimensionFourScale g slope ∨ PhysicalTraceSignal g slope ∨
    ∃ (N p : ℕ → ℕ) (r : ℕ → ℝ) (ρ : Measure ℝ), StrictMono N ∧
      Tendsto r atTop (𝓝[>] 0) ∧ Tendsto (fun i => resolution (N i) (r i)) atTop atTop ∧
      TraceTouch ρ ∧ ∀ t : ℝ, 0 < t →
        Tendsto (fun i => meshSquare g slope (N i) (p i) (r i*t))
          atTop (𝓝 (t^8 * localSquare (energyRead ρ) t)) ∧
        0 < retainedSquare t ∧ retainedSquare t ≤ t^8 * localSquare (energyRead ρ) t ∧
        (∀ᶠ i in atTop, retainedSquare t / 2 < meshSquare g slope (N i) (p i) (r i*t)) := by
  rcases trace_modes hg hs with a|b|⟨N,p,r,ρ,mono,hr,sh,mesh,L,h,_⟩
  · exact Or.inl a
  · exact Or.inr (.inl b)
  refine Or.inr (.inr ⟨N,p,r,ρ,mono,tendsto_nhdsWithin_iff.mpr
    ⟨sh,hr.mono fun _ e => e.1⟩,mesh,h,fun t ht => ?_⟩)
  have lim := L.square mono.tendsto_atTop hr mesh sh ht
  have lo := retainedSquare_pos ht
  exact ⟨lim,lo,h.retained ht,lim.eventually (lt_mem_nhds
    ((half_lt_self lo).trans_le (h.retained ht)))⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_cut_modes
