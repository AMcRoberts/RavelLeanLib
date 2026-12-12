import Foundations.Substitutions.WilsonTick.RavelTraceSandwich

/-!
# From per-block drift to the logarithmic law (YM echo of `PhysicalTimeDecay.blocked_decay`)

The PC layer turns a fixed loss per depth block into decay in physical time
(`Foundations.Spectral.PhysicalTimeDecay.blocked_decay`). The same bookkeeping one level up turns a
fixed increment of the inverse coupling per dyadic block into the logarithmic short-distance law:

* `drift_linear`: if `u (s+1) - u s → c` and `u` is monotone, then `u s / s → c`.
* `log_law_of_drift`: if `x (r/2) - x r → c > 0` as `r → 0` (`x` nonincreasing in `r`), and
  `G r = A r / (r^8 · x r ^ 2)` with `A r → A₀`, then `r^8 (log r⁻¹)^2 · G r → A₀ (log 2)^2 / c^2`.

For the trace law, `x` is the inverse squared coupling at scale `r` and `A` the leading-order
(free) two-point amplitude; `c = 2 b₀ log 2`.
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology Real

noncomputable section

/-- **Linear growth from a per-block drift.** -/
theorem drift_linear (u : ℝ → ℝ) (hmono : Monotone u) {c : ℝ}
    (hdrift : Tendsto (fun s => u (s + 1) - u s) atTop (𝓝 c)) :
    Tendsto (fun s => u s / s) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp hdrift (ε / 2) (by positivity)
  set S0 := max S 1
  have hstep : ∀ s ≥ S0, |u (s + 1) - u s - c| < ε / 2 := fun s hs => by
    have := hS s (le_trans (le_max_left _ _) hs); rwa [Real.dist_eq] at this
  -- after n steps from a base point b ∈ [S0, S0+1]
  have walk : ∀ n : ℕ, ∀ b, S0 ≤ b →
      |u (b + n) - u b - n * c| ≤ n * (ε / 2) := by
    intro n
    induction n with
    | zero => intro b _; simp
    | succ n ih =>
      intro b hb
      have h1 := ih b hb
      have h2 := hstep (b + n) (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      push_cast
      rw [show b + (n + 1 : ℝ) = (b + n) + 1 by ring]
      calc |u (b + n + 1) - u b - (n + 1) * c|
          = |(u (b + n + 1) - u (b + n) - c) + (u (b + n) - u b - n * c)| := by ring_nf
        _ ≤ |u (b + n + 1) - u (b + n) - c| + |u (b + n) - u b - n * c| := abs_add_le _ _
        _ ≤ ε / 2 + n * (ε / 2) := by linarith
        _ = (n + 1) * (ε / 2) := by ring
  -- bounded base values
  set B := max |u S0| |u (S0 + 1)|
  -- choose a large threshold
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ s ≥ T, (2 * B + |c| * (S0 + 1) + 1) / s < ε / 2 ∧ 0 < s ∧ S0 + 1 ≤ s := by
    refine ⟨max (S0 + 1) (2 * (2 * B + |c| * (S0 + 1) + 1) / ε + 1), fun s hs => ?_⟩
    have hs1 : S0 + 1 ≤ s := le_trans (le_max_left _ _) hs
    have hS0 : 1 ≤ S0 := le_max_right _ _
    have hs0 : 0 < s := by linarith
    refine ⟨?_, hs0, hs1⟩
    rw [div_lt_iff₀ hs0]
    have hs2 : 2 * (2 * B + |c| * (S0 + 1) + 1) / ε + 1 ≤ s := le_trans (le_max_right _ _) hs
    have : 2 * (2 * B + |c| * (S0 + 1) + 1) / ε < s := by linarith
    rw [div_lt_iff₀ hε] at this
    linarith
  refine ⟨T, fun s hs => ?_⟩
  obtain ⟨hsmall, hs0, hs1⟩ := hT s hs
  rw [Real.dist_eq]
  -- write s = b + n with b ∈ [S0, S0 + 1)
  obtain ⟨n, hfl, hfl2⟩ : ∃ n : ℕ, (n : ℝ) ≤ s - S0 ∧ s - S0 < n + 1 :=
    ⟨⌊s - S0⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = s - n := ⟨_, rfl⟩
  have hb0 : S0 ≤ b := by rw [hbdef]; linarith
  have hb1 : b < S0 + 1 := by rw [hbdef]; linarith
  have hsb : s = b + n := by rw [hbdef]; ring
  have hw := walk n b hb0
  rw [← hsb] at hw
  have hub : |u b| ≤ B := by
    have l1 := hmono hb0
    have l2 := hmono hb1.le
    simp only [B]
    rcases le_total 0 (u b) with h | h
    · rw [abs_of_nonneg h]; exact le_trans l2 (le_trans (le_abs_self _) (le_max_right _ _))
    · rw [abs_of_nonpos h]; exact le_trans (neg_le_neg l1) (le_trans (neg_le_abs _) (le_max_left _ _))
  have hn_le : (n : ℝ) ≤ s := by
    have : (0 : ℝ) < S0 := by linarith [le_max_right S 1]
    linarith
  have hb_nonneg : 0 ≤ b := by
    have : (0 : ℝ) < S0 := by linarith [le_max_right S 1]
    linarith
  -- u s / s - c = (u s - u b - n c)/s + (u b - b c)/s
  have key : u s / s - c = (u s - u b - n * c) / s + (u b - b * c) / s := by
    field_simp; rw [hsb]; ring
  rw [key]
  calc |(u s - u b - n * c) / s + (u b - b * c) / s|
      ≤ |(u s - u b - n * c) / s| + |(u b - b * c) / s| := abs_add_le _ _
    _ ≤ (n * (ε / 2)) / s + (B + |c| * (S0 + 1)) / s := by
        rw [abs_div, abs_div, abs_of_pos hs0]
        gcongr
        calc |u b - b * c| ≤ |u b| + |b * c| := abs_sub _ _
          _ ≤ B + |c| * (S0 + 1) := by
              rw [abs_mul, abs_of_nonneg hb_nonneg]
              nlinarith [abs_nonneg c]
    _ ≤ ε / 2 + (2 * B + |c| * (S0 + 1) + 1) / s := by
        have h1 : (n * (ε / 2)) / s ≤ ε / 2 := by
          rw [div_le_iff₀ hs0]; nlinarith
        have h2 : (B + |c| * (S0 + 1)) / s ≤ (2 * B + |c| * (S0 + 1) + 1) / s := by
          apply div_le_div_of_nonneg_right _ hs0.le
          have : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
          linarith
        linarith
    _ < ε := by linarith

theorem two_rpow_neg_tendsto :
    Tendsto (fun s : ℝ => (2 : ℝ) ^ (-s)) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun s => Set.mem_Ioi.mpr (by positivity)⟩
  have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num) |>.comp
    (tendsto_rpow_atTop_of_base_gt_one (b := (2 : ℝ)) (by norm_num) |>.comp tendsto_id)
  refine h.congr fun s => ?_
  simp only [Function.comp_apply, id, Real.rpow_neg_one]
  rw [Real.rpow_neg (by norm_num)]

theorem logb_inv_tendsto :
    Tendsto (fun r : ℝ => Real.logb 2 r⁻¹) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  exact (Real.tendsto_logb_atTop (by norm_num)).comp h1

/-- **The logarithmic law from a per-block drift.** -/
theorem log_law_of_drift (x A G : ℝ → ℝ) {c A₀ : ℝ} (hc : 0 < c)
    (hx : AntitoneOn x (Set.Ioi 0))
    (hdrift : Tendsto (fun r => x (r / 2) - x r) (𝓝[>] 0) (𝓝 c))
    (hA : Tendsto A (𝓝[>] 0) (𝓝 A₀))
    (hG : ∀ r, 0 < r → r < 1 → G r = A r / (r ^ 8 * x r ^ 2)) :
    Tendsto (fun r => zoomWeight r * G r) (𝓝[>] 0) (𝓝 (A₀ * Real.log 2 ^ 2 / c ^ 2)) := by
  set u : ℝ → ℝ := fun s => x ((2 : ℝ) ^ (-s)) with hu
  have hmono : Monotone u := by
    intro s t hst
    simp only [hu]
    apply hx (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hdu : Tendsto (fun s => u (s + 1) - u s) atTop (𝓝 c) := by
    refine (hdrift.comp two_rpow_neg_tendsto).congr fun s => ?_
    simp only [hu, Function.comp_apply]
    congr 2
    rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one]
    ring
  have hq := drift_linear u hmono hdu
  -- along s = log₂ r⁻¹
  have hs := logb_inv_tendsto
  have hq' : Tendsto (fun r => u (Real.logb 2 r⁻¹) / Real.logb 2 r⁻¹) (𝓝[>] 0) (𝓝 c) := hq.comp hs
  have hlim : Tendsto (fun r => Real.log 2 ^ 2 * A r / (u (Real.logb 2 r⁻¹) / Real.logb 2 r⁻¹) ^ 2)
      (𝓝[>] 0) (𝓝 (Real.log 2 ^ 2 * A₀ / c ^ 2)) :=
    (tendsto_const_nhds.mul hA).div (hq'.pow 2) (by positivity)
  rw [show A₀ * Real.log 2 ^ 2 / c ^ 2 = Real.log 2 ^ 2 * A₀ / c ^ 2 by ring]
  refine hlim.congr' ?_
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 := by
    have : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact mem_nhdsWithin_of_mem_nhds this
  filter_upwards [hev, self_mem_nhdsWithin] with r hr1 hr0
  have hr0' : (0 : ℝ) < r := hr0
  have hrinv : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr0', hr1⟩
  have hlog : 0 < Real.log r⁻¹ := Real.log_pos hrinv
  have hpow : (2 : ℝ) ^ (-Real.logb 2 r⁻¹) = r := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity), inv_inv]
  have hlogb : Real.logb 2 r⁻¹ * Real.log 2 = Real.log r⁻¹ := by
    rw [Real.logb]; field_simp
  have hxr : u (Real.logb 2 r⁻¹) = x r := by simp only [hu, hpow]
  rw [hxr, hG r hr0' hr1, zoomWeight]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb : 0 < Real.logb 2 r⁻¹ := by
    rw [← hlogb] at hlog; exact pos_of_mul_pos_left hlog hl2.le
  rw [← hlogb]
  rcases eq_or_ne (x r) 0 with h | h
  · simp [h]
  · field_simp

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.log_law_of_drift
