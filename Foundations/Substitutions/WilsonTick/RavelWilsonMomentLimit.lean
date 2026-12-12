import Foundations.Substitutions.WilsonTick.RavelWilsonTranslation

/-!
# Plaquette traces settle at the identity

* `trace_dev_sq_le`: for a gauge-group matrix `A`, `‖tr A - m‖² ≤ 2 m (m - Re tr A)`;
* `prod_sub_pow_le`: telescoping for products of bounded factors;
* `ravel_moment_close`: every `k`-point moment of our tokens is within
  `k m^k √(2 m² e)` of `m^k`, where `e` bounds the expected energy of each plaquette.

With the decoupling bound, `e → 0` as the mesh shrinks, so all token moments converge to
`m^k`, uniformly in the insertion points.
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter
open scoped Topology

noncomputable section

variable {g : GaugeGroup}

private lemma entry_dev_sq (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z - 1‖ ^ 2 ≤ 2 - 2 * z.re := by
  have h1 : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  nlinarith

/-- **W2.** A gauge-group matrix's trace is close to `m` when its real part is. -/
theorem trace_dev_sq_le (A : g.image) :
    ‖(gmat A).trace - ((g.n + 1 : ℕ) : ℂ)‖ ^ 2 ≤
      2 * ((g.n + 1 : ℕ) : ℝ) * (((g.n + 1 : ℕ) : ℝ) - (gmat A).trace.re) := by
  have hu : gmat A ∈ Matrix.unitaryGroup (Fin (g.n + 1)) ℂ := (A : UnitaryRepresentation g.n).2
  have hsum : (gmat A).trace - ((g.n + 1 : ℕ) : ℂ) = ∑ i, (gmat A i i - 1) := by
    rw [Finset.sum_sub_distrib, Matrix.trace]; simp
  have hre : (gmat A).trace.re = ∑ i, (gmat A i i).re := by
    rw [Matrix.trace, Complex.re_sum]; rfl
  have hnorm : ‖(gmat A).trace - ((g.n + 1 : ℕ) : ℂ)‖ ≤ ∑ i, ‖gmat A i i - 1‖ := by
    rw [hsum]; exact norm_sum_le _ _
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖gmat A i i - 1‖)
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hdiag : ∑ i, ‖gmat A i i - 1‖ ^ 2 ≤ ∑ i : Fin (g.n + 1), (2 - 2 * (gmat A i i).re) :=
    Finset.sum_le_sum fun i _ => entry_dev_sq _ (entry_norm_bound_of_unitary hu i i)
  have hdiag' : ∑ i : Fin (g.n + 1), (2 - 2 * (gmat A i i).re) =
      2 * (((g.n + 1 : ℕ) : ℝ) - (gmat A).trace.re) := by
    rw [hre, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp; ring
  have h0 : 0 ≤ ‖(gmat A).trace - ((g.n + 1 : ℕ) : ℂ)‖ := norm_nonneg _
  calc ‖(gmat A).trace - ((g.n + 1 : ℕ) : ℂ)‖ ^ 2 ≤ (∑ i, ‖gmat A i i - 1‖) ^ 2 :=
        pow_le_pow_left₀ h0 hnorm 2
    _ ≤ ((g.n + 1 : ℕ) : ℝ) * ∑ i, ‖gmat A i i - 1‖ ^ 2 := by exact_mod_cast hcs
    _ ≤ ((g.n + 1 : ℕ) : ℝ) * (2 * (((g.n + 1 : ℕ) : ℝ) - (gmat A).trace.re)) := by
        rw [← hdiag']; gcongr
    _ = _ := by ring

/-- Telescoping for products of factors bounded by `M ≥ 1`, against a constant of norm `M`. -/
theorem prod_sub_pow_le {k : ℕ} (a : Fin k → ℂ) (b : ℂ) {M : ℝ} (hM : 1 ≤ M) (hb : ‖b‖ = M)
    (ha : ∀ i, ‖a i‖ ≤ M) : ‖∏ i, a i - b ^ k‖ ≤ M ^ k * ∑ i, ‖a i - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_succ']
    have ih' := ih (fun i => a i.succ) (fun i => ha i.succ)
    have hR : ‖∏ i : Fin k, a i.succ‖ ≤ M ^ k := by
      rw [norm_prod]
      calc ∏ i : Fin k, ‖a i.succ‖ ≤ ∏ _i : Fin k, M :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ha i.succ
        _ = M ^ k := by simp
    have hM0 : 0 ≤ M := by linarith
    have hMk : M ^ k ≤ M ^ (k + 1) := pow_le_pow_right₀ hM (Nat.le_succ k)
    have hS : 0 ≤ ∑ i : Fin k, ‖a i.succ - b‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have split : a 0 * ∏ i : Fin k, a i.succ - b * b ^ k =
        a 0 * (∏ i : Fin k, a i.succ - b ^ k) + (a 0 - b) * b ^ k := by ring
    rw [split]
    calc ‖a 0 * (∏ i : Fin k, a i.succ - b ^ k) + (a 0 - b) * b ^ k‖
        ≤ ‖a 0‖ * ‖∏ i : Fin k, a i.succ - b ^ k‖ + ‖a 0 - b‖ * ‖b‖ ^ k := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ M * (M ^ k * ∑ i : Fin k, ‖a i.succ - b‖) + ‖a 0 - b‖ * M ^ k := by
          rw [hb]; gcongr
          · exact ha 0
      _ ≤ M ^ (k + 1) * (‖a 0 - b‖ + ∑ i : Fin k, ‖a i.succ - b‖) := by
          have hd := norm_nonneg (a 0 - b)
          have e1 : M * (M ^ k * ∑ i : Fin k, ‖a i.succ - b‖) =
              M ^ (k + 1) * ∑ i : Fin k, ‖a i.succ - b‖ := by ring
          have e2 := mul_le_mul_of_nonneg_left hMk hd
          rw [e1, mul_add]
          linarith

/-- A plaquette trace's mean distance from `m` is controlled by the plaquette's energy. -/
theorem plaqTrace_dev_expect_le {l : ℕ+} (x : Site l) (d : Directions) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    ∫ U, ‖plaqTrace d x U - ((g.n + 1 : ℕ) : ℂ)‖ ∂wilsonLaw g l β haar ≤
      Real.sqrt (2 * ((g.n + 1 : ℕ) : ℝ) ^ 2 * ∫ U, plaqEnergy x d U ∂wilsonLaw g l β haar) := by
  set μ := wilsonLaw g l β haar
  set m : ℝ := ((g.n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by simp [m]; positivity
  set f : Configuration g l → ℝ := fun U => ‖plaqTrace d x U - ((g.n + 1 : ℕ) : ℂ)‖ ^ 2
  have hcont : Continuous fun U : Configuration g l => plaqTrace d x U := plaqTrace_continuous d x
  have hf : Continuous f := ((hcont.sub continuous_const).norm).pow 2
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ U, f U ≤ 2 * m ^ 2 * plaqEnergy x d U := by
    intro U
    have := trace_dev_sq_le (plaquette U x d.val.1 d.val.2)
    have e : 2 * m * (m - (gmat (plaquette U x d.val.1 d.val.2)).trace.re) =
        2 * m ^ 2 * plaqEnergy x d U := by
      simp only [plaqEnergy, m]; field_simp
    simp only [f, plaqTrace]
    rw [← e]; exact this
  have jensen : ∫ U, Real.sqrt (f U) ∂μ ≤ Real.sqrt (∫ U, f U ∂μ) :=
    (Real.strictConcaveOn_sqrt.concaveOn).le_map_integral Real.continuous_sqrt.continuousOn
      isClosed_Ici (Eventually.of_forall fun U => Set.mem_Ici.mpr (sq_nonneg _)) hfi
      ((Real.continuous_sqrt.comp hf).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hroot : ∀ U, Real.sqrt (f U) = ‖plaqTrace d x U - ((g.n + 1 : ℕ) : ℂ)‖ :=
    fun U => Real.sqrt_sq (norm_nonneg _)
  simp_rw [hroot] at jensen
  refine jensen.trans (Real.sqrt_le_sqrt ?_)
  rw [← integral_const_mul]
  exact integral_mono hfi ((plaqEnergy_continuous x d).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _) |>.const_mul _) hsq

/-- **W3.** Every `k`-point moment of our tokens is within `m^k · k · √(2 m² e)` of `m^k`,
whenever every plaquette has expected energy at most `e`. -/
theorem ravel_moment_close (slope : ℝ) (N p : ℕ) {k : ℕ} (v : Fin k → Directions)
    (x : Fin k → Site ((ravelWilsonFamily g slope).period p *
      (ravelWilsonFamily g slope).denominator N)) {e : ℝ}
    (he : ∀ y d, ∫ U, plaqEnergy y d U ∂wilsonLaw g ((ravelWilsonFamily g slope).period p *
      (ravelWilsonFamily g slope).denominator N) ((ravelWilsonFamily g slope).beta N p)
        (ravelWilsonFamily g slope).haar ≤ e) :
    ‖(ravelWilsonFamily g slope).finiteMoment N p v x - ((g.n + 1 : ℕ) : ℂ) ^ k‖ ≤
      ((g.n + 1 : ℕ) : ℝ) ^ k * (k * Real.sqrt (2 * ((g.n + 1 : ℕ) : ℝ) ^ 2 * e)) := by
  set μ := wilsonLaw g ((ravelWilsonFamily g slope).period p * (ravelWilsonFamily g slope).denominator N)
    ((ravelWilsonFamily g slope).beta N p) (ravelWilsonFamily g slope).haar
  have : IsProbabilityMeasure (ravelWilsonFamily g slope).haar := (ravelWilsonFamily g slope).probability
  set m : ℝ := ((g.n + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by simp [m]
  have hcont : ∀ i, Continuous fun U => (ravelWilsonFamily g slope).insertion N p (v i) (x i) U :=
    fun i => plaqTrace_continuous (v i) (x i)
  have hprod : Continuous fun U => ∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U :=
    continuous_finset_prod _ fun i _ => hcont i
  have hint : Integrable (fun U => ∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U) μ :=
    hprod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff : (ravelWilsonFamily g slope).finiteMoment N p v x - ((g.n + 1 : ℕ) : ℂ) ^ k =
      ∫ U, (∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ) ^ k) ∂μ := by
    rw [integral_sub hint (integrable_const _), integral_const]
    simp [Measure.real]
    rfl
  have hpt : ∀ U, ‖∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ) ^ k‖ ≤
      m ^ k * ∑ i, ‖(ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ)‖ := fun U =>
    prod_sub_pow_le _ _ hm1 (Complex.norm_natCast _) fun i =>
      (plaqTrace_norm_le (v i) (x i) U).trans (le_of_eq (by simp [m]))
  have hdev : ∀ i, Integrable (fun U => ‖(ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ)‖) μ :=
    fun i => ((hcont i).sub continuous_const).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hdiff]
  calc ‖∫ U, (∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ) ^ k) ∂μ‖
      ≤ ∫ U, ‖∏ i, (ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ) ^ k‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U, m ^ k * ∑ i, ‖(ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ)‖ ∂μ :=
        integral_mono ((hprod.sub continuous_const).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((integrable_finsetSum _ fun i _ => hdev i).const_mul _) hpt
    _ = m ^ k * ∑ i, ∫ U, ‖(ravelWilsonFamily g slope).insertion N p (v i) (x i) U - ((g.n + 1 : ℕ) : ℂ)‖ ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hdev i]
    _ ≤ m ^ k * ∑ _i : Fin k, Real.sqrt (2 * m ^ 2 * e) := by
        gcongr with i
        exact (plaqTrace_dev_expect_le (x i) (v i) _ _).trans
          (Real.sqrt_le_sqrt (by gcongr; exact he _ _))
    _ = m ^ k * (k * Real.sqrt (2 * m ^ 2 * e)) := by simp

/-- The per-plaquette energy budget at coupling `β`. -/
def plaqBudget (m β : ℝ) : ℝ := 2 / β * (8 * m ^ 2 * Real.log (2 * ⌈β⌉₊ + 1) + 48 * m ^ 4)

theorem plaqBudget_tendsto (m : ℝ) : Tendsto (plaqBudget m) atTop (𝓝 0) := by
  have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at hlog
  have hinv : Tendsto (fun β : ℝ => 1 / β) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero
  have upper : Tendsto (fun β : ℝ => 16 * m ^ 2 * (Real.log β / β) +
      (16 * m ^ 2 * Real.log 5 + 96 * m ^ 4) * (1 / β)) atTop (𝓝 0) := by
    simpa using (hlog.const_mul (16 * m ^ 2)).add (hinv.const_mul (16 * m ^ 2 * Real.log 5 + 96 * m ^ 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    unfold plaqBudget
    have : 0 ≤ Real.log (2 * ⌈β⌉₊ + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) ⌈β⌉₊; linarith)
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ0 : 0 < β := by linarith
    have hceil : (⌈β⌉₊ : ℝ) ≤ β + 1 := (Nat.ceil_lt_add_one hβ0.le).le
    have hlogle : Real.log (2 * ⌈β⌉₊ + 1) ≤ Real.log 5 + Real.log β := by
      rw [← Real.log_mul (by norm_num) hβ0.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    unfold plaqBudget
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
    have key : 2 / β * (8 * m ^ 2 * Real.log (2 * ⌈β⌉₊ + 1) + 48 * m ^ 4) ≤
        2 / β * (8 * m ^ 2 * (Real.log 5 + Real.log β) + 48 * m ^ 4) := by
      gcongr
    refine key.trans (le_of_eq ?_)
    field_simp
    ring

/-- Every plaquette's expected energy is within the budget, for `β ≥ 1`. -/
theorem plaqEnergy_within_budget {l : ℕ+} (x : Site l) (d : Directions) {β : ℝ} (hβ : 1 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] :
    ∫ U, plaqEnergy x d U ∂wilsonLaw g l β haar ≤ plaqBudget ((g.n : ℝ) + 1) β := by
  have hS := wilson_energy_le l hβ haar
  have hcardL : (Fintype.card (Site l × Axis) : ℝ) = Fintype.card (Site l) * 4 := by
    rw [Fintype.card_prod]; simp
  have hcardF : (Fintype.card (Site l × Directions) : ℝ) = Fintype.card (Site l) * 6 := by
    rw [Fintype.card_prod]; norm_cast
  rw [hcardL, hcardF] at hS
  have hc : (0 : ℝ) < Fintype.card (Site l) := by exact_mod_cast Fintype.card_pos
  refine (plaqEnergy_expect_le x d β haar).trans ?_
  rw [div_le_iff₀ hc]
  refine hS.trans (le_of_eq ?_)
  unfold plaqBudget; ring

/-- **Token moments converge.** For our family with positive slope, every `k`-point moment of
plaquette-trace tokens converges to `m^k` as the mesh shrinks, uniformly in the volume, the
tokens and the insertion points. -/
theorem ravel_moments_tendsto {slope : ℝ} (hs : 0 < slope) (k : ℕ) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ p (v : Fin k → Directions)
      (x : Fin k → Site ((ravelWilsonFamily g slope).period p *
        (ravelWilsonFamily g slope).denominator N)),
      ‖(ravelWilsonFamily g slope).finiteMoment N p v x - ((g.n + 1 : ℕ) : ℂ) ^ k‖ ≤ ε := by
  intro ε hε
  set m : ℝ := ((g.n + 1 : ℕ) : ℝ)
  -- the coupling grows without bound
  have hβ : Tendsto (fun N : ℕ => slope * Real.log ((N : ℝ) + 2)) atTop atTop := by
    refine Tendsto.const_mul_atTop hs (Real.tendsto_log_atTop.comp ?_)
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  -- the moment error tends to zero
  have herr : Tendsto (fun N : ℕ => m ^ k * (k * Real.sqrt (2 * m ^ 2 *
      plaqBudget ((g.n : ℝ) + 1) (slope * Real.log ((N : ℝ) + 2))))) atTop (𝓝 0) := by
    have h0 := (plaqBudget_tendsto ((g.n : ℝ) + 1)).comp hβ
    have h1 : Tendsto (fun N : ℕ => Real.sqrt (2 * m ^ 2 *
        plaqBudget ((g.n : ℝ) + 1) (slope * Real.log ((N : ℝ) + 2)))) atTop (𝓝 0) := by
      have := ((h0.const_mul (2 * m ^ 2)).sqrt)
      simpa using this
    simpa using (h1.const_mul (k : ℝ)).const_mul (m ^ k)
  filter_upwards [herr.eventually (gt_mem_nhds hε) |>.mono fun N h => h.le,
    hβ.eventually (eventually_ge_atTop 1)] with N hN hβN
  intro p v x
  have : IsProbabilityMeasure (ravelWilsonFamily g slope).haar := (ravelWilsonFamily g slope).probability
  have : (ravelWilsonFamily g slope).haar.IsHaarMeasure := (ravelWilsonFamily g slope).invariantHaar
  refine (ravel_moment_close slope N p v x fun y d => ?_).trans hN
  exact plaqEnergy_within_budget y d hβN _

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravel_moment_close
#print axioms Foundations.Substitutions.WilsonTick.trace_dev_sq_le
#print axioms Foundations.Substitutions.WilsonTick.prod_sub_pow_le
#print axioms Foundations.Substitutions.WilsonTick.ravel_moments_tendsto
