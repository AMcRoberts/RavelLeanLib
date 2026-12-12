import Mathlib

/-! From the mixture to every phase.

`ChallengeSpec`: Wilson convergence is stated for the mixture `correlation none`; reconstruction uses
the phase `selected`; `mixture` says `∫ correlation (some i) dP = correlation none`. The phase space
is a compact metric space, `P` is a probability measure with full support, and the phase
correlations are continuous in the phase.

`phase_transfer`: let `F i t` be, in each phase `i`, a nonnegative log-convex function of the time
separation (`F t² ≤ F (t - s) F (t + s)`, which reflection positivity and time translation give for
a reflected pair), continuous in the phase at each time. If the mixture `∫ F i t dP` decays like
`C e^{-m t}`, then **every** phase, in particular the selected one, satisfies
`F i t ≤ e^{-m (t - t₁)} F i t₁` for `0 < t₁ < t`. No spectral measure is used. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [P.IsOpenPosMeasure]

/-- Log-convexity propagates a ratio lower bound along the arithmetic progression `t₀ + k s`. -/
lemma ratio_chain {f : ℝ → ℝ} {s t₀ ρ : ℝ} (hs : 0 < s) (ht : s < t₀) (hρ : 0 < ρ)
    (hpos : ∀ t, 0 < t → 0 ≤ f t)
    (hlc : ∀ t, s < t → f t ^ 2 ≤ f (t - s) * f (t + s))
    (h0 : 0 < f t₀) (h1 : ρ * f (t₀ - s) < f t₀) :
    ∀ k : ℕ, ρ ^ k * f t₀ ≤ f (t₀ + k * s) ∧ ρ * f (t₀ + k * s) ≤ f (t₀ + (k + 1) * s) := by
  -- first step: `f (t₀ + s) ≥ ρ f t₀`
  have hprev : 0 < f (t₀ - s) := by
    rcases (hpos (t₀ - s) (by linarith)).lt_or_eq with h | h
    · exact h
    · have := hlc t₀ ht
      rw [← h, zero_mul] at this
      nlinarith
  have step : ∀ t, s < t → 0 < f (t - s) → ρ * f (t - s) ≤ f t → 0 < f t →
      ρ * f t ≤ f (t + s) := by
    intro t hts hp hr hf
    have hl := hlc t hts
    -- `ρ f t · f (t - s) ≤ f t · f t ≤ f (t - s) f (t + s)`
    have : ρ * f t * f (t - s) ≤ f (t + s) * f (t - s) := by nlinarith
    exact le_of_mul_le_mul_right this hp
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul, le_refl,
      true_and]
    exact step t₀ ht hprev h1.le h0
  | succ k ih =>
    obtain ⟨ihA, ihB⟩ := ih
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfk : 0 < f (t₀ + k * s) := lt_of_lt_of_le (mul_pos (pow_pos hρ k) h0) ihA
    have e1 : t₀ + ((k + 1 : ℕ) : ℝ) * s = t₀ + (k + 1) * s := by push_cast; ring
    have e2 : t₀ + (k + 1) * s - s = t₀ + k * s := by ring
    have e3 : t₀ + (k + 1) * s + s = t₀ + ((k + 1 : ℕ) + 1) * s := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [e1, pow_succ]
      nlinarith
    · rw [e1, ← e3]
      refine step _ (by nlinarith) (by rw [e2]; exact hfk) (by rw [e2]; exact ihB) ?_
      exact lt_of_lt_of_le (mul_pos hρ hfk) ihB

/-- Phase transfer of an exponential decay rate from the mixture to every phase. -/
theorem phase_transfer {F : Ω → ℝ → ℝ} {m C T : ℝ}
    (hpos : ∀ i t, 0 < t → 0 ≤ F i t)
    (hlc : ∀ i s t, 0 < s → s < t → F i t ^ 2 ≤ F i (t - s) * F i (t + s))
    (hcont : ∀ t, Continuous fun i => F i t)
    (hdec : ∀ t, T ≤ t → ∫ i, F i t ∂P ≤ C * Real.exp (-m * t))
    (i₀ : Ω) {t₁ t : ℝ} (h₁ : 0 < t₁) (h : t₁ < t) :
    F i₀ t ≤ Real.exp (-m * (t - t₁)) * F i₀ t₁ := by
  set s := t - t₁ with hsdef
  have hs : 0 < s := by linarith
  have ht : s < t := by linarith
  have ht1 : t - s = t₁ := by ring
  set e := Real.exp (-m * s)
  have he : 0 < e := Real.exp_pos _
  by_contra hcon
  rw [not_le] at hcon
  set a := F i₀ t₁
  set b := F i₀ t
  have ha : 0 ≤ a := hpos i₀ t₁ h₁
  have hb : e * a < b := hcon
  have hb0 : 0 < b := lt_of_le_of_lt (mul_nonneg he.le ha) hb
  -- a ratio strictly above `e` still below `b / a`
  set ρ := e + (b - e * a) / (a + 1)
  have hρe : e < ρ := by
    have : 0 < (b - e * a) / (a + 1) := div_pos (by linarith) (by linarith)
    linarith
  have hρa : ρ * a < b := by
    have hq : (b - e * a) / (a + 1) * a < b - e * a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    calc ρ * a = e * a + (b - e * a) / (a + 1) * a := by ring
      _ < e * a + (b - e * a) := by linarith
      _ = b := by ring
  have hρ : 0 < ρ := he.trans hρe
  -- an open neighbourhood of `i₀` where the same ratio and size hold
  set U := {i | ρ * F i (t - s) < F i t ∧ b / 2 < F i t}
  have hU : IsOpen U :=
    (isOpen_lt ((hcont (t - s)).const_smul ρ) (hcont t)).inter (isOpen_lt continuous_const (hcont t))
  have hiU : i₀ ∈ U := ⟨by rw [ht1]; exact hρa, by linarith⟩
  have hPU : 0 < (P U).toReal := ENNReal.toReal_pos (hU.measure_pos P ⟨i₀, hiU⟩).ne'
    (measure_ne_top P U)
  -- lower bound along `t + k s` on `U`
  have chain : ∀ i ∈ U, ∀ k : ℕ, ρ ^ k * (b / 2) ≤ F i (t + k * s) := by
    intro i hi k
    have hi0 : 0 < F i t := by linarith [hi.2]
    obtain ⟨hA, -⟩ := ratio_chain hs ht hρ (hpos i) (fun t' ht' => hlc i s t' hs ht') hi0 hi.1 k
    calc ρ ^ k * (b / 2) ≤ ρ ^ k * F i t := mul_le_mul_of_nonneg_left hi.2.le (pow_nonneg hρ.le k)
      _ ≤ _ := hA
  -- integrability of each time slice
  have hint : ∀ t', Integrable (fun i => F i t') P := fun t' => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont t').continuousOn
    exact Integrable.of_bound (hcont t').aestronglyMeasurable M
      (Eventually.of_forall fun i => hM i (Set.mem_univ _))
  have lower : ∀ k : ℕ, (P U).toReal * (ρ ^ k * (b / 2)) ≤ ∫ i, F i (t + k * s) ∂P := by
    intro k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hnn : 0 ≤ᵐ[P] fun i => F i (t + k * s) :=
      Eventually.of_forall fun i => hpos i _ (by nlinarith)
    calc (P U).toReal * (ρ ^ k * (b / 2)) = ∫ _ in U, ρ ^ k * (b / 2) ∂P := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ ∫ i in U, F i (t + k * s) ∂P :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top P U)) (hint _).integrableOn
            hU.measurableSet fun i hi => chain i hi k
      _ ≤ ∫ i, F i (t + k * s) ∂P := setIntegral_le_integral (hint _) hnn
  -- compare with the decay of the mixture
  have hgrow : Tendsto (fun k : ℕ => (ρ / e) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div he).mpr hρe)
  have hK : ∀ᶠ k : ℕ in atTop, T ≤ t + k * s := by
    obtain ⟨K, hK⟩ := exists_nat_ge ((T - t) / s)
    refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have : (T - t) / s ≤ k := hK.trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hs] at this
    linarith
  set D := |C| * Real.exp (-m * t) / ((P U).toReal * (b / 2))
  obtain ⟨k, hk1, hk2⟩ := (hK.and (hgrow.eventually_gt_atTop D)).exists
  have hup := hdec _ hk1
  have hlow := lower k
  have hexp : Real.exp (-m * (t + k * s)) = Real.exp (-m * t) * e ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [hexp] at hup
  have hek : 0 < e ^ k := pow_pos he k
  have hc : (P U).toReal * (ρ ^ k * (b / 2)) ≤ |C| * Real.exp (-m * t) * e ^ k := by
    have : C * (Real.exp (-m * t) * e ^ k) ≤ |C| * Real.exp (-m * t) * e ^ k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le) hek.le
    linarith
  have hpos' : 0 < (P U).toReal * (b / 2) := mul_pos hPU (by linarith)
  have : (ρ / e) ^ k ≤ D := by
    rw [div_pow, div_le_iff₀ hek]
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos']
    nlinarith
  linarith

end Foundations.Substitutions.WilsonTick
