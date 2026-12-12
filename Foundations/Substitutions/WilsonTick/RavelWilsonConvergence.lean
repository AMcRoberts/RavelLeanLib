import Foundations.Substitutions.WilsonTick.RavelRiemann

/-!
# Wilson convergence for our family

`ravel_converges`: for every gauge group, every positive slope and every increasing volume
order, the smeared lattice moments of our plaquette-trace tokens converge, in the challenge's
mesh-then-volume order, to the constant correlation `m^k`.

Ingredients: the token moments converge uniformly (`ravel_moments_tendsto`), and lattice
Riemann sums of test functions converge (`riemann_tendsto`).
-/

namespace Foundations.Substitutions.WilsonTick

open YangMills MeasureTheory Filter
open scoped Topology

noncomputable section

variable {g : GaugeGroup}

/-- Component bound for configurations. -/
theorem points_coord_le {k : ℕ} (x : Points k) (i : Fin k) (a : Axis) : |x i a| ≤ ‖x‖ := by
  have h1 : ‖(x i) a‖ ≤ ‖x i‖ := PiLp.norm_apply_le (x i) a
  have h2 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
  rw [← Real.norm_eq_abs]; exact h1.trans h2

/-- The smeared moment, written as a Riemann sum over our lattice points. -/
theorem ravel_smear_eq (slope : ℝ) (N p : ℕ) {k : ℕ} (v : Fin k → Directions)
    (t : WilsonFamily.SeparatedTest k) :
    (ravelWilsonFamily g slope).smear N p v t =
      ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
        ∑ x : Fin k → Site (⟨2 * p + 2, by omega⟩ * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
          t (unflat k (latticePoint x)) * (ravelWilsonFamily g slope).finiteMoment N p v x := by
  unfold WilsonFamily.smear
  rw [Complex.ofReal_pow]
  rfl

/-- **Wilson convergence for our family.** -/
theorem ravel_converges {slope : ℝ} (hs : 0 < slope) (order : ℕ → ℕ) (horder : StrictMono order) :
    (ravelWilsonFamily g slope).Converges order
      (fun {n} _ _ => ((g.n + 1 : ℕ) : ℂ) ^ n) := by
  intro k v t
  set c : ℂ := ((g.n + 1 : ℕ) : ℂ) ^ k
  have htc : Continuous t := t.continuous
  -- every test is eventually suitable
  have hsuit : ∀ᶠ j : ℕ in atTop, (ravelWilsonFamily g slope).suitable (order j) t := by
    obtain ⟨R, hR⟩ := t.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Points k)
    have hto : Tendsto (fun j => ((order j : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp horder.tendsto_atTop
    filter_upwards [hto.eventually (eventually_gt_atTop (2 * R))] with j hj
    intro x hx i a
    have hxR : ‖x‖ ≤ R := by simpa using hR hx
    have hc := points_coord_le x i a
    have hP : (((ravelWilsonFamily g slope).period (order j)).val : ℝ) = 2 * (order j : ℝ) + 2 := by
      simp [ravelWilsonFamily]
    rw [hP]
    constructor <;> [linarith [neg_abs_le (x i a)]; linarith [le_abs_self (x i a)]]
  refine ⟨hsuit, fun _ => c * ∫ x, t x, fun p hp => ?_, ?_⟩
  · -- the mesh limit at a suitable volume
    set P : ℕ+ := ⟨2 * p + 2, by omega⟩
    have hsupp : ∀ x, t x ≠ 0 → ∀ i a, -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2 := by
      intro x hx i a
      have := hp (subset_tsupport _ hx) i a
      simpa [ravelWilsonFamily, P] using this
    have hA := (riemann_tendsto P (fun x => t x) htc hsupp).comp (tendsto_add_atTop_nat 1)
    have habs : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ i a,
        -((P : ℝ) / 2) < x i a ∧ x i a < (P : ℝ) / 2 := fun x hx =>
      hsupp x (by intro h; apply hx; simp [h])
    have hB := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp htc.norm) habs).comp (tendsto_add_atTop_nat 1)
    set A : ℕ → ℂ := fun N => ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
      ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩), t (unflat k (latticePoint x))
    set B : ℕ → ℂ := fun N => ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
      ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
        ((‖t (unflat k (latticePoint x))‖ : ℝ) : ℂ)
    have hA' : Tendsto A atTop (𝓝 (∫ x, t x)) := hA
    have hB' : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := hB
    -- B is eventually bounded in norm
    set K : ℝ := ‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + 1
    have hK : ∀ᶠ N in atTop, ‖B N‖ ≤ K :=
      (hB'.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun N h => h.le
    have hBre : ∀ N, ‖B N‖ = ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k)) *
        ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
          ‖t (unflat k (latticePoint x))‖) := by
      intro N
      simp only [B]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    -- the error term vanishes
    have herr : Tendsto (fun N => (ravelWilsonFamily g slope).smear N p v t - c * A N) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hK0 : 0 < K := by positivity
      filter_upwards [hK, ravel_moments_tendsto (g := g) hs k (η / (2 * K)) (by positivity)]
        with N hKN hmom
      rw [dist_zero_right, ravel_smear_eq slope N p v t]
      have split : ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
            ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
              t (unflat k (latticePoint x)) * (ravelWilsonFamily g slope).finiteMoment N p v x - c * A N =
          ((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
            ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
              t (unflat k (latticePoint x)) * ((ravelWilsonFamily g slope).finiteMoment N p v x - c) := by
        simp only [A, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [split]
      have hw : (0 : ℝ) ≤ ((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) := by positivity
      calc ‖((((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) : ℝ) : ℂ) *
            ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
              t (unflat k (latticePoint x)) * ((ravelWilsonFamily g slope).finiteMoment N p v x - c)‖
          ≤ ((N + 1 + 1 : ℕ) : ℝ)⁻¹ ^ (4 * k) *
            ∑ x : Fin k → Site (P * ⟨N + 1 + 1, (N + 1).succ_pos⟩),
              ‖t (unflat k (latticePoint x))‖ * (η / (2 * K)) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
            gcongr
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
            rw [norm_mul]
            gcongr
            exact hmom p v x
        _ = ‖B N‖ * (η / (2 * K)) := by rw [hBre, ← Finset.sum_mul]; ring
        _ ≤ K * (η / (2 * K)) := by gcongr
        _ < η := by field_simp; linarith
    have hlim := herr.add (hA'.const_mul c)
    simp only [sub_add_cancel, zero_add] at hlim
    exact hlim
  · -- the volume limit is constant
    have : ∫ x, t x * ((g.n + 1 : ℕ) : ℂ) ^ k = c * ∫ x, t x := by
      rw [integral_mul_const, mul_comm]
    rw [this]
    exact tendsto_const_nhds

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravel_converges
