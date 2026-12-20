import Foundations.Substitutions.WilsonTick.RavelCarrierPairing
import Foundations.Substitutions.WilsonTick.RavelPeriodicWeight

/-! # A single bound for the periodic, critically normalized trace field -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {l : ℕ+}

theorem uniform_slice_abs (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x y : Site l) : |sliceTwo μ x y| ≤ 24^2 := by
  have mean : sliceMean μ ≤ 24 := by
    have q := integral_mono (μ := μ)
      ((symE_continuous 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (24:ℝ)) (symE_bounded _)
    simpa [sliceMean] using q
  have mn : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
  have b (z : Site l) (U : Configuration g l) : |symE z U - sliceMean μ| ≤ 24 :=
    abs_le.mpr ⟨by linarith [symE_nonnegative z U],by linarith [symE_bounded z U]⟩
  have e (U : Configuration g l) :
      ‖(symE x U - sliceMean μ) * (symE y U - sliceMean μ)‖ ≤ 24^2 := by
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (b x U) (b y U) (abs_nonneg _) (by norm_num)
  simpa [sliceTwo,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall e)

theorem critical_placement_bound (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ K > 0, ∀ᶠ N in atTop, ∀ p : ℕ, ∀ d : Site (ravelLattice g slope N p),
      ∀ r : ℝ, 0 ≤ r → r ≤ traceRadius → r ≤ (tickDistance d:ℝ)/(2*((N:ℝ)+2)) →
      r^8 * |traceDisplacement g slope (traceNormalization g slope) N p d| ≤ K := by
  obtain ⟨K,hK,h⟩ := normalization_upper hg hs
  refine ⟨max 1 (2^8 * K * 24^2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [h,envelope_exact hg hs] with N bound env p d r hr fit small
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  by_cases wide : 2 ≤ r*D
  · have pos : 0 < r := lt_of_le_of_ne hr (by intro eq; rw [← eq,zero_mul] at wide; linarith)
    have k : 1 ≤ oddScale r N := Nat.le_floor (by push_cast; change (1:ℝ) ≤ r*D/2; linarith)
    have a : (oddScale r N : ℝ) ≤ r*D/2 := Nat.floor_le (by positivity)
    have c : 2*oddScale r N+1 ≤ tickDistance d := by
      have e := (le_div_iff₀ (by positivity : 0 < 2*D)).mp small
      have j : (2:ℝ)*(oddScale r N:ℝ)+1 ≤ tickDistance d := by linarith
      exact_mod_cast j
    obtain ⟨lo,hi⟩ := le_min_iff.mp c
    have len : (ravelLattice g slope N p).val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
    have ax := (trace_strip_max (g := g) hs.le (traceNormalization g slope) N p k
      (by omega)).2 ⟨d,⟨lo,hi⟩,rfl⟩
    have log : 1 ≤ Real.log r⁻¹ := by
      have j := Real.log_le_log (inv_pos.mpr radius_pos) (inv_anti₀ pos fit)
      rw [Real.log_inv,traceRadius,Real.log_exp,neg_neg] at j
      exact j
    have w : r^8 ≤ zoomWeight r := le_mul_of_one_le_right (by positivity) (one_le_pow₀ log)
    exact (mul_le_mul w ax (abs_nonneg _)
      (zoomWeight_pos pos (fit.trans_lt radius_lt)).le).trans
      ((env.1 p r pos fit k).trans (le_max_left _ _))
  · let W := ravelWilsonFamily g slope
    have : IsProbabilityMeasure W.haar := W.probability
    let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
    have b := uniform_slice_abs μ 0 d
    unfold traceDisplacement
    dsimp only
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),← mul_assoc]
    have z : r^8 * traceNormalization g slope N ^ 2 ≤ 2^8*K := by
      apply (mul_le_mul_of_nonneg_left bound (pow_nonneg hr 8)).trans
      change r^8*(K*D^8) ≤ _
      rw [mul_left_comm,← mul_pow,mul_comm K]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (le_of_not_ge wide) 8) hK.le
    exact (mul_le_mul z b (abs_nonneg _) (by positivity)).trans (le_max_right _ _)

abbrev traceLabels : Fin 2 → RavelTraceToken := fun _ => .trace 1

theorem critical_pair_bound (hg : g.IsSimple) (hs : 0 < slope) :
    let C := criticalFamily g slope
    ∃ K > 0, ∀ᶠ N in atTop, ∀ p : ℕ, ∀ x : Fin 2 → Site (C.period p * C.denominator N),
      ‖clockWeight p (pairPlace C N p x) * C.finiteMoment N p traceLabels x‖ ≤ K := by
  intro C
  obtain ⟨K,hK,b⟩ := critical_placement_bound hg hs
  refine ⟨K,hK,?_⟩
  filter_upwards [b] with N e p x
  have f : C.finiteMoment N p traceLabels x =
      (traceDisplacement g slope (traceNormalization g slope) N p (x 1-x 0) : ℂ) := by
    have eq : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    have a := ravelTraceMoment_at_pair (g := g) slope (traceNormalization g slope) N p (x 0) (x 1)
    rw [eq] at a
    exact a
  rw [f,clockWeight,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ clockRadius p (pairPlace C N p x)^8),Real.norm_eq_abs]
  unfold C
  rw [radius_at_pair (g := g) (slope := slope) (N := N) (p := p) x]
  exact e p _ _ (le_min radius_pos.le (by positivity)) (min_le_left _ _) (min_le_right _ _)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.critical_pair_bound
