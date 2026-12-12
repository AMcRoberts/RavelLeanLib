import Mathlib

/-!
# From scale sequences to the short-distance law, without semantics

OAI reaches the trace short-distance law through `Gallery` → `Scribe` → `border` → `outside`, a
subsequence argument wrapped in ultrafilters. Its analytic content is just this:

`short_distance_of_scales`: let `E` be nonincreasing on `(0, ∞)` (spectral positivity). Suppose
along scales `r i → 0` with `r (i+1) / r i → 1` the rescaled value
`r^8 (log r⁻¹)^2 E(r)` converges to `A`. Then `s^8 (log s⁻¹)^2 E(s) → A` as `s → 0⁺`.

The prefactor `w(s) = s^8 (log s⁻¹)^2` is increasing on `(0, e^{-1/4})`, so on each window
`[r (i+1), r i]` monotonicity of `E` sandwiches `w(s) E(s)` between rescaled values at the
endpoints, up to the prefactor ratio, which tends to `1`.
-/

namespace Foundations.Substitutions.WilsonTick

open Filter Topology Real

noncomputable section

/-- The short-distance prefactor `s^8 (log s⁻¹)^2`. -/
def zoomWeight (s : ℝ) : ℝ := s ^ 8 * (Real.log s⁻¹) ^ 2

theorem zoomWeight_pos {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : 0 < zoomWeight s := by
  unfold zoomWeight
  have : 0 < Real.log s⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hs, hs1⟩)
  positivity

/-- On small scales the prefactor is monotone: for `0 < s ≤ t ≤ e^{-1}`, `w s ≤ w t`. -/
theorem zoomWeight_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ Real.exp (-1)) :
    zoomWeight s ≤ zoomWeight t := by
  have ht0 : 0 < t := lt_of_lt_of_le hs hst
  have ht1 : t < 1 := lt_of_le_of_lt ht (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); simpa using this)
  have hs1 : s < 1 := lt_of_le_of_lt hst ht1
  -- `log t⁻¹ ≥ 1` on this range, and `s^8 (log s⁻¹)^2 ≤ t^8 (log t⁻¹)^2` follows from
  -- `x ↦ x^4 log x⁻¹` being increasing on `(0, e^{-1/4})`.
  set u := Real.log s⁻¹
  set v := Real.log t⁻¹
  have hv1 : 1 ≤ v := by
    have : Real.exp 1 ≤ t⁻¹ := by
      rw [show Real.exp 1 = (Real.exp (-1))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_anti₀ ht0 ht
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have huv : u = v + Real.log (t / s) := by
    simp only [u, v]
    rw [Real.log_inv, Real.log_inv, Real.log_div ht0.ne' hs.ne']; ring
  have hlog : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs)
  have hq : 1 ≤ t / s := (one_le_div hs).mpr hst
  -- s^4 u ≤ t^4 v
  have key : s ^ 4 * u ≤ t ^ 4 * v := by
    rw [huv]
    set q := t / s
    have htq : t = q * s := by simp [q]; field_simp
    rw [htq]
    have hl : Real.log q ≤ q - 1 := hlog
    have hq0 : 0 ≤ Real.log q := Real.log_nonneg hq
    have hs4 : 0 < s ^ 4 := by positivity
    -- (q^4 - 1) v ≥ (q - 1) ≥ log q  since v ≥ 1 and q^4 - 1 ≥ q - 1
    have h1 : q - 1 ≤ q ^ 4 - 1 := by
      have : q ≤ q ^ 4 := by
        calc q = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ 4 := pow_le_pow_right₀ hq (by norm_num)
      linarith
    have h2 : (q ^ 4 - 1) ≤ (q ^ 4 - 1) * v := by nlinarith [hq, hv1]
    have : v + Real.log q ≤ q ^ 4 * v := by nlinarith
    calc s ^ 4 * (v + Real.log q) ≤ s ^ 4 * (q ^ 4 * v) := mul_le_mul_of_nonneg_left this hs4.le
      _ = (q * s) ^ 4 * v := by ring
  have hu0 : 0 ≤ u := Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hs, hs1.le⟩)
  unfold zoomWeight
  have : (s ^ 4 * u) ^ 2 ≤ (t ^ 4 * v) ^ 2 := pow_le_pow_left₀ (by positivity) key 2
  calc s ^ 8 * u ^ 2 = (s ^ 4 * u) ^ 2 := by ring
    _ ≤ (t ^ 4 * v) ^ 2 := this
    _ = t ^ 8 * v ^ 2 := by ring

/-- The prefactor ratio between consecutive scales tends to `1` when the scale ratio does. -/
theorem zoomWeight_ratio_tendsto (r : ℕ → ℝ) (hr0 : ∀ i, 0 < r i)
    (hrlim : Tendsto r atTop (𝓝 0)) (hratio : Tendsto (fun i => r (i + 1) / r i) atTop (𝓝 1)) :
    Tendsto (fun i => zoomWeight (r i) / zoomWeight (r (i + 1))) atTop (𝓝 1) := by
  -- `w(r_i)/w(r_{i+1}) = (r_i/r_{i+1})^8 · (log r_i⁻¹ / log r_{i+1}⁻¹)^2`
  have hinv : Tendsto (fun i => r i / r (i + 1)) atTop (𝓝 1) := by
    have := hratio.inv₀ one_ne_zero
    simpa [inv_div] using this
  have hlogr : Tendsto (fun i => Real.log (r (i + 1))⁻¹) atTop atTop := by
    have h1 : Tendsto (fun i => (r (i + 1))⁻¹) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hrlim.comp (tendsto_add_atTop_nat 1), Eventually.of_forall fun i => hr0 (i + 1)⟩))
    exact Real.tendsto_log_atTop.comp h1
  have hq : Tendsto (fun i => Real.log (r i / r (i + 1))) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
    rw [Real.log_one] at this
    exact this
  have hlq : Tendsto (fun i => Real.log (r i)⁻¹ / Real.log (r (i + 1))⁻¹) atTop (𝓝 1) := by
    have hsplit : ∀ᶠ i in atTop, Real.log (r i)⁻¹ / Real.log (r (i + 1))⁻¹ =
        1 - Real.log (r i / r (i + 1)) / Real.log (r (i + 1))⁻¹ := by
      filter_upwards [hlogr.eventually (eventually_gt_atTop 0)] with i hi
      rw [Real.log_div (hr0 i).ne' (hr0 (i + 1)).ne', Real.log_inv, Real.log_inv]
      rw [Real.log_inv] at hi
      have hD : Real.log (r (i + 1)) ≠ 0 := (neg_pos.mp hi).ne
      field_simp
      ring
    refine Tendsto.congr' (EventuallyEq.symm hsplit) ?_
    have := hq.div_atTop hlogr
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have heq : ∀ᶠ i in atTop, zoomWeight (r i) / zoomWeight (r (i + 1)) =
      (r i / r (i + 1)) ^ 8 * (Real.log (r i)⁻¹ / Real.log (r (i + 1))⁻¹) ^ 2 := by
    filter_upwards [hlogr.eventually (eventually_gt_atTop 0)] with i hi
    unfold zoomWeight
    have h0 := hr0 (i + 1)
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  simpa using (hinv.pow 8).mul (hlq.pow 2)

/-- **Short-distance law from a scale sequence.** If `E ≥ 0` is nonincreasing on `(0, ∞)`
and the rescaled values converge to `A` along scales `r i ↓ 0` with ratios tending to `1`,
then `s^8 (log s⁻¹)^2 E(s) → A` as `s → 0⁺`. -/
theorem short_distance_of_scales (E : ℝ → ℝ) (hE : AntitoneOn E (Set.Ioi 0))
    (hEpos : ∀ s, 0 < s → 0 ≤ E s) (r : ℕ → ℝ) (hr0 : ∀ i, 0 < r i)
    (hdec : ∀ i, r (i + 1) ≤ r i) (hrlim : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun i => r (i + 1) / r i) atTop (𝓝 1)) {A : ℝ}
    (hconv : Tendsto (fun i => zoomWeight (r i) * E (r i)) atTop (𝓝 A)) :
    Tendsto (fun s => zoomWeight s * E s) (𝓝[>] 0) (𝓝 A) := by
  set a : ℕ → ℝ := fun i => zoomWeight (r i) * E (r i)
  set ρ : ℕ → ℝ := fun i => zoomWeight (r i) / zoomWeight (r (i + 1))
  have hρ : Tendsto ρ atTop (𝓝 1) := zoomWeight_ratio_tendsto r hr0 hrlim hratio
  have hU : Tendsto (fun i => ρ i * a (i + 1)) atTop (𝓝 A) := by
    simpa using hρ.mul (hconv.comp (tendsto_add_atTop_nat 1))
  have hL : Tendsto (fun i => a i / ρ i) atTop (𝓝 A) := by
    have := hconv.div hρ one_ne_zero
    rw [div_one] at this
    exact this
  have hsmall : ∀ᶠ i in atTop, r i ≤ Real.exp (-1) ∧ r i < 1 :=
    hrlim.eventually ((eventually_le_nhds (Real.exp_pos (-1))).and (eventually_lt_nhds one_pos))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨I, hI⟩ := eventually_atTop.mp ((hU.eventually (Metric.ball_mem_nhds A hε)).and
    ((hL.eventually (Metric.ball_mem_nhds A hε)).and hsmall))
  filter_upwards [Ioc_mem_nhdsGT (hr0 I)] with s hs
  obtain ⟨hs0, hsI⟩ := hs
  -- the window containing `s`
  have hex : ∃ k, r (I + k + 1) < s := by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hrlim.eventually (gt_mem_nhds hs0))
    exact ⟨J, hJ _ (by omega)⟩
  set k := Nat.find hex
  have hk : r (I + k + 1) < s := Nat.find_spec hex
  have hk' : s ≤ r (I + k) := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · simpa [h0] using hsI
    · have := Nat.find_min hex (show k - 1 < k by omega)
      push Not at this
      have e : I + (k - 1) + 1 = I + k := by omega
      rwa [e] at this
  set i := I + k
  obtain ⟨hUi, hLi, hri, hri1⟩ := hI i (by omega)
  have hi1 := hr0 (i + 1)
  have hw1 : 0 < zoomWeight (r (i + 1)) :=
    zoomWeight_pos hi1 (lt_of_le_of_lt (hdec i) hri1)
  have hwi : 0 < zoomWeight (r i) := zoomWeight_pos (hr0 i) hri1
  have hws : 0 < zoomWeight s := zoomWeight_pos hs0 (lt_of_le_of_lt hk' hri1)
  have hρw : ρ i * zoomWeight (r (i + 1)) = zoomWeight (r i) := by
    simp only [ρ]; field_simp
  -- upper bound
  have upper : zoomWeight s * E s ≤ ρ i * a (i + 1) := by
    have h1 : zoomWeight s ≤ zoomWeight (r i) := zoomWeight_mono hs0 hk' hri
    have h2 : E s ≤ E (r (i + 1)) := hE hi1 hs0 hk.le
    calc zoomWeight s * E s ≤ zoomWeight (r i) * E (r (i + 1)) :=
          mul_le_mul h1 h2 (hEpos s hs0) hwi.le
      _ = ρ i * a (i + 1) := by rw [← hρw]; simp only [a]; ring
  -- lower bound
  have lower : a i / ρ i ≤ zoomWeight s * E s := by
    have h1 : zoomWeight (r (i + 1)) ≤ zoomWeight s :=
      zoomWeight_mono hi1 hk.le (hk'.trans hri)
    have h2 : E (r i) ≤ E s := hE hs0 (hr0 i) hk'
    have hρ0 : 0 < ρ i := div_pos hwi hw1
    calc a i / ρ i = zoomWeight (r (i + 1)) * E (r i) := by
          rw [div_eq_iff hρ0.ne']; simp only [a]; rw [← hρw]; ring
      _ ≤ zoomWeight s * E s := mul_le_mul h1 h2 (hEpos _ (hr0 i)) hws.le
  rw [Real.dist_eq] at hUi hLi ⊢
  rw [abs_lt] at hUi hLi ⊢
  constructor <;> linarith [hUi.1, hUi.2, hLi.1, hLi.2]

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.short_distance_of_scales
