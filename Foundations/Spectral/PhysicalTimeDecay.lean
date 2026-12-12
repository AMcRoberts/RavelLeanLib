import Mathlib

/-! Physical-time normalization of a loss estimate on bounded depth blocks. -/

namespace Foundations.Spectral.PhysicalTimeDecay

open MeasureTheory Filter

/-- Once the loss pays for the whole surviving squared residual, a
fixed fraction disappears at every block end. -/
theorem contraction_from_loss {u v C : ℝ} (hC : 0 ≤ C) (h : v ≤ C * (u - v)) :
    v ≤ (C / (1 + C)) * u := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 + C)]
  linarith only [h]

/-- Area of the positive even-time covariance on a strip of `N` cuts.
A persistent direction contributes at every pair of cuts in the strip. -/
theorem strip_area_lower (V : ℕ → ℝ) (mono : Antitone V) (N : ℕ) :
    (N : ℝ) ^ 2 * V (N - 1) ≤
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, V (max (i - j) (j - i)) := by
  calc
    _ = ∑ _ ∈ Finset.range N, ∑ _ ∈ Finset.range N, V (N - 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact mono (by omega)

/-- A bound on the physical strip area that grows only with its length
gives strict loss once the strip is longer than the area constant. -/
theorem blocked_loss_from_strip_area (V : ℕ → ℝ) (mono : Antitone V)
    {a C : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (area : a ^ 2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      V (max (i - j) (j - i))) ≤ C * (a * N) * V 0) :
    V (N - 1) ≤ (C / (a * N)) * V 0 := by
  have hp : 0 < a * (N : ℝ) := mul_pos ha (by exact_mod_cast hN)
  have h := mul_le_mul_of_nonneg_left (strip_area_lower V mono N) (sq_nonneg a)
  have h' : (a * (N : ℝ)) ^ 2 * V (N - 1) ≤ C * (a * N) * V 0 := by
    calc
      _ = a ^ 2 * ((N : ℝ) ^ 2 * V (N - 1)) := by ring
      _ ≤ _ := h.trans area
  have h'' : (a * (N : ℝ)) * ((a * (N : ℝ)) * V (N - 1)) ≤
      (a * (N : ℝ)) * (C * V 0) := by
    calc
      _ = (a * (N : ℝ)) ^ 2 * V (N - 1) := by ring
      _ ≤ C * (a * N) * V 0 := h'
      _ = _ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  have hp' := le_of_mul_le_mul_left h'' hp
  simpa only [mul_comm (V (N - 1)) (a * (N : ℝ))] using hp'

/-- A seam charge bounded independently of strip length is paid once
per gluing. Normalizing the dyadic strip area makes the charges summable. -/
theorem dyadic_seam_budget (area : ℕ → ℝ) {C : ℝ}
    (glue : ∀ j : ℕ, area (j + 1) ≤ 2 * area j + C) (j : ℕ) :
    area j ≤ (2 : ℝ) ^ j * (area 0 + C) - C := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    linarith only [glue j, ih]

/-- The number of lattice ticks per block may grow. A bound on the
physical duration of a block and a fixed fractional loss suffice. -/
theorem blocked_decay (V : ℕ → ℝ) (hV : ∀ j, 0 ≤ V j) (mono : Antitone V)
    {K : ℕ} (hK : 0 < K) {a T m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (physical : a * K ≤ T) (step : ∀ j, V (j + K) ≤ Real.exp (-m * T) * V j)
    (j : ℕ) : V j ≤ V 0 * Real.exp (m * T - m * (a * j)) := by
  have blocks (k : ℕ) : V (K * k) ≤ Real.exp (-m * T * (k : ℝ)) * V 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.mul_succ]
        calc
          _ ≤ Real.exp (-m * T) * V (K * k) := step _
          _ ≤ Real.exp (-m * T) * (Real.exp (-m * T * (k : ℝ)) * V 0) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
          _ = _ := by rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]; congr 2; ring
  let k := j / K
  have low : K * k ≤ j := by
    dsimp [k]
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have high : j < K * (k + 1) := by
    dsimp [k]
    have h := Nat.mod_lt j hK
    have e := Nat.mod_add_div j K
    rw [Nat.mul_succ]
    omega
  have q : a * j ≤ T * ((k : ℝ) + 1) := by
    have hj : (j : ℝ) ≤ (K : ℝ) * (k + 1) := by exact_mod_cast high.le
    calc
      _ ≤ a * ((K : ℝ) * (k + 1)) := mul_le_mul_of_nonneg_left hj ha.le
      _ = (a * (K : ℝ)) * (k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right physical (by positivity)
  calc
    _ ≤ V (K * k) := mono low
    _ ≤ Real.exp (-m * T * (k : ℝ)) * V 0 := blocks k
    _ = V 0 * Real.exp (-m * T * (k : ℝ)) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left q hm.le
      linarith only [h])) (hV 0)

/-- The common physical-time bound passes to any convergent family of
the corresponding correlations. -/
theorem limit_decay {ι : Type*} {l : Filter ι} [l.NeBot]
    {c scale : ι → ℝ} {c₀ t C m : ℝ}
    (hc : Tendsto c l (nhds c₀)) (ht : Tendsto scale l (nhds t))
    (bound : ∀ᶠ i in l, |c i| ≤ C * Real.exp (-m * scale i)) :
    |c₀| ≤ C * Real.exp (-m * t) := by
  have he : Tendsto (fun i => C * Real.exp (-m * scale i)) l
      (nhds (C * Real.exp (-m * t))) :=
    tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul (-m)))
  exact le_of_tendsto_of_tendsto hc.abs he bound

/-- A positive spectral measure cannot place mass below the observed
exponential decay rate. -/
theorem spectral_interval_zero (ν : Measure ℝ) [IsFiniteMeasure ν] {r m C : ℝ}
    (hr : r < m) (hi : ∀ j : ℕ, Integrable (fun E : ℝ => Real.exp (-(j : ℝ) * E)) ν)
    (decay : ∀ j : ℕ, (∫ E, Real.exp (-(j : ℝ) * E) ∂ν) ≤ C * Real.exp (-m * (j : ℝ))) :
    ν (Set.Iic r) = 0 := by
  have low (j : ℕ) : Real.exp (-(j : ℝ) * r) * ν.real (Set.Iic r) ≤
      ∫ E, Real.exp (-(j : ℝ) * E) ∂ν := by
    have e := setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
      (hi j).integrableOn measurableSet_Iic (fun E hE =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr (Nat.cast_nonneg j))))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at e
    exact e.trans (setIntegral_le_integral (hi j)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le))
  have exp_pos := Real.exp_pos (r - m)
  have a (j : ℕ) : ν.real (Set.Iic r) ≤ C * Real.exp (r - m) ^ j := by
    have h := (low j).trans (decay j)
    calc
      _ ≤ (C * Real.exp (-m * (j : ℝ))) / Real.exp (-(j : ℝ) * r) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm (ν.real _)] using h)
      _ = _ := by
        rw [mul_div_assoc, ← Real.exp_sub, ← Real.exp_nat_mul]
        congr 2
        ring
  have lim : Tendsto (fun j : ℕ => C * Real.exp (r - m) ^ j) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one exp_pos.le
      (Real.exp_lt_one_iff.mpr (sub_neg.mpr hr))
    simpa using h.const_mul C
  exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
    (le_antisymm (ge_of_tendsto' lim a) measureReal_nonneg)

end Foundations.Spectral.PhysicalTimeDecay
