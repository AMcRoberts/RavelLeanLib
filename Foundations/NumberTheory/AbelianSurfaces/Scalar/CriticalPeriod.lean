/- Ravel Project, various models
At the critical exponent the untruncated square estimate loses all decay.
Apply the multiplicity bound to the excess above a fixed threshold only. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodEnergy

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Filter Topology
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {m : Measure Y}

def excess (f : Y → ℂ) (k : ℕ) (y : Y) : ℝ := max (‖f y‖ ^ 2 - k) 0

theorem excess_vanishes {f : Y → ℂ} (hf : MemLp f 2 m) :
    Tendsto (fun k => ∫ y, excess f k y ∂m) atTop (𝓝 0) := by
  have hi : Integrable (fun y => ‖f y‖ ^ 2) m :=
    (show MemLp f (↑(2:ℕ)) m by simpa using hf).integrable_norm_pow (by decide)
  rw [← integral_zero Y ℝ (μ := m)]
  apply tendsto_integral_of_dominated_convergence (fun y => ‖f y‖ ^ 2) _ hi _
  · filter_upwards with y
    obtain ⟨n,hn⟩ := exists_nat_gt (‖f y‖ ^ 2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (max_eq_right (sub_nonpos.mpr
      (hn.le.trans (Nat.cast_le.mpr hk)))).symm
  · intro k
    exact (hi.aestronglyMeasurable.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
  · intro k
    filter_upwards with y
    unfold excess
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (by positivity)) (sq_nonneg _)

theorem critical_growth {f : Y → ℂ} (hf : MemLp f 2 m) (C a : ℝ)
    (est : ∀ n k : ℕ, ((n:ℝ)+1)^4 * a ≤ k + C * ((n:ℝ)+1)^4 * ∫ y, excess f k y ∂m) :
    a ≤ 0 := by
  by_contra! ha
  have lim := (excess_vanishes hf).const_mul C
  rw [mul_zero] at lim
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (half_pos ha))).exists
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ) / (a/2))
  have big := (div_lt_iff₀ (half_pos ha)).mp hn
  have hpow : (n:ℝ) ≤ ((n:ℝ)+1)^4 :=
    le_trans (by linarith : (n:ℝ) ≤ (n:ℝ)+1)
      (le_self_pow₀ (by simp) (by decide))
  have h := mul_le_mul_of_nonneg_right hpow (half_pos ha).le
  have lt := mul_lt_mul_of_pos_left hk (by positivity : 0 < ((n:ℝ)+1)^4)
  linarith [est n k]

variable {U B : Type} [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U]
  [BorelSpace U] [SecondCountableTopology U] [TopologicalSpace B] [CompactSpace B]
  [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
  (ν : Measure U) [IsProbabilityMeasure ν] (vol : Measure B) [IsProbabilityMeasure vol]
  [vol.IsOpenPosMeasure] [TopologicalSpace Y]

/-- Local critical period lemma. Only positive excesses are charged to the
quotient. The two geometric inputs are dilation and counting on each slice. -/
theorem critical_period {f : Y → ℂ} (hf : MemLp f 2 m) (cf : Continuous f)
    (orbit : ℕ → B → U → Y) (co : ∀ n, Continuous (Function.uncurry (orbit n)))
    (P : B → ℂ) (cp : Continuous P)
    (scale : ∀ n b, (∫ u, f (orbit n b u) ∂ν) = (((n:ℂ)+1)^2) * P b)
    (C : ℝ) (count : ∀ n k u, (∫ b, excess f k (orbit n b u) ∂vol) ≤
      C * ((n:ℝ)+1)^4 * ∫ y, excess f k y ∂m) : P = 0 := by
  have e : Continuous (fun b => ‖P b‖^2) := cp.norm.pow 2
  have ei := e.integrable_of_hasCompactSupport (μ := vol) (HasCompactSupport.of_compactSpace _)
  suffices h : (∫ b, ‖P b‖^2 ∂vol) ≤ 0 by
    have ae := (integral_eq_zero_iff_of_nonneg (fun b => sq_nonneg _) ei).mp
      (le_antisymm h (integral_nonneg fun _ => sq_nonneg _))
    have eq := Measure.eq_of_ae_eq ae e continuous_const
    ext b : 1
    simpa using congrFun eq b
  apply critical_growth hf C
  intro n k
  let g (b : B) (u : U) := excess f k (orbit n b u)
  have cg : Continuous (Function.uncurry g) :=
    (((cf.comp (co n)).norm.pow 2).sub continuous_const).max continuous_const
  have ig := cg.integrable_of_hasCompactSupport (μ := vol.prod ν) (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ b, ((k:ℝ) + ∫ u, g b u ∂ν) ∂vol := by
      apply integral_mono (ei.const_mul _) ((integrable_const _).add ig.integral_prod_left)
      intro b
      have cb : Continuous (fun u => f (orbit n b u)) :=
        cf.comp ((co n).comp (continuous_const.prodMk continuous_id))
      have ib : Integrable (g b) ν := (cg.comp (continuous_const.prodMk continuous_id) :
        Continuous (g b)).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
      have h := average_le ν _ cb
      rw [scale, norm_mul, norm_pow, show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by
        simpa using Complex.norm_real ((n:ℝ)+1) |>.trans (Real.norm_of_nonneg (by positivity))] at h
      have ih := (cb.norm.pow 2).integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
      have j : (∫ u, ‖f (orbit n b u)‖^2 ∂ν) ≤ ∫ u, ((k:ℝ) + g b u) ∂ν := by
        apply integral_mono ih ((integrable_const _).add ib)
        intro u
        exact sub_le_iff_le_add'.mp (le_max_left _ _)
      rw [integral_add (integrable_const _) ib] at j
      simp only [integral_const,probReal_univ,one_smul] at j
      change ((n:ℝ)+1)^4 * ‖P b‖^2 ≤ k + ∫ u, g b u ∂ν
      rw [show ((n:ℝ)+1)^4 * ‖P b‖^2 = (((n:ℝ)+1)^2 * ‖P b‖)^2 by ring]
      exact h.trans j
    _ ≤ _ := by
      have gi : Integrable (fun b => ∫ u, g b u ∂ν) vol := ig.integral_prod_left
      rw [integral_add (integrable_const _) gi, integral_integral_swap (f := g) ig]
      simp only [integral_const,probReal_univ,one_smul]
      apply add_le_add le_rfl
      exact (integral_mono ig.integral_prod_right (integrable_const _) (fun u => count n k u)).trans
        (by simp)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
