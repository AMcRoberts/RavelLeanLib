import Mathlib

/-!
# Packing and covering counts of balls in a finite-dimensional normed space

With `d = finrank ℝ E` and an additive Haar measure:

* `card_le_of_separated`: an `ε`-separated finite subset of the closed `ρ`-ball has at most
  `((2ρ + ε)/ε)^d` points.
* `card_ge_of_net`: an `ε`-net of the closed `ρ`-ball has at least `(ρ/ε)^d` points.
* `exists_separated_net`: there is a finite `ε`-separated subset of the `ρ`-ball that is also an
  `ε`-net of it.

These are the counting inputs of the Haar small-ball comparison in the exponential chart.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Metric Module

noncomputable section

section Measured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

include μ

/-- Pairwise `ε`-separated (in norm). -/
def Separated (ε : ℝ) (S : Finset E) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ ‖x - y‖

theorem unit_ball_pos_finite : μ (ball (0 : E) 1) ≠ 0 ∧ μ (ball (0 : E) 1) ≠ ⊤ :=
  ⟨(measure_ball_pos μ 0 one_pos).ne', measure_ball_lt_top.ne⟩

/-- **Separated sets are small.** -/
theorem card_le_of_separated {ρ ε : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (S : Finset E)
    (hS : ∀ x ∈ S, ‖x‖ ≤ ρ) (hsep : Separated ε S) :
    (S.card : ℝ) ≤ ((2 * ρ + ε) / ε) ^ finrank ℝ E := by
  set d := finrank ℝ E
  obtain ⟨hc0, hctop⟩ := unit_ball_pos_finite μ
  have hdisj : (S : Set E).PairwiseDisjoint fun x => ball x (ε / 2) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have := hsep x hx y hy hxy
    linarith
  have hsub : (⋃ x ∈ S, ball x (ε / 2)) ⊆ ball (0 : E) (ρ + ε / 2) := by
    intro y hy
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [mem_ball, dist_zero_right]
    have := norm_le_insert' y x
    have := hS x hx
    linarith
  have hmeas := measure_biUnion_finset (μ := μ) hdisj (fun x _ => measurableSet_ball)
  have hle := (measure_mono (μ := μ) hsub)
  rw [hmeas] at hle
  simp_rw [Measure.addHaar_ball_of_pos μ _ (half_pos hε),
    Measure.addHaar_ball_of_pos μ _ (by positivity : (0:ℝ) < ρ + ε / 2)] at hle
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hc0 hctop).mp hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
  have ha : 0 < (ε / 2) ^ d := by positivity
  have : (S.card : ℝ) ≤ (ρ + ε / 2) ^ d / (ε / 2) ^ d := (le_div_iff₀ ha).mpr hle'
  rw [← div_pow] at this
  convert this using 2
  field_simp

/-- **Nets are large.** -/
theorem card_ge_of_net {ρ ε : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (S : Finset E)
    (hnet : ∀ x : E, ‖x‖ ≤ ρ → ∃ s ∈ S, ‖x - s‖ ≤ ε) :
    (ρ / ε) ^ finrank ℝ E ≤ S.card := by
  set d := finrank ℝ E
  obtain ⟨hc0, hctop⟩ := unit_ball_pos_finite μ
  have hsub : closedBall (0 : E) ρ ⊆ ⋃ s ∈ S, closedBall s ε := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    obtain ⟨s, hs, hxs⟩ := hnet x hx
    simp only [Set.mem_iUnion, mem_closedBall, dist_eq_norm]
    exact ⟨s, hs, hxs⟩
  have hle := (measure_mono (μ := μ) hsub).trans (measure_biUnion_finset_le (μ := μ) S _)
  simp_rw [Measure.addHaar_closedBall μ _ hρ, Measure.addHaar_closedBall μ _ hε.le] at hle
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hle
  have hle' := (ENNReal.mul_le_mul_iff_left hc0 hctop).mp hle
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle'
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact hle'

/-- **A separated net exists**, with the packing bound on its size. -/
theorem exists_separated_net {ρ ε : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ S : Finset E, (∀ s ∈ S, ‖s‖ ≤ ρ) ∧ Separated ε S ∧
      (∀ x : E, ‖x‖ ≤ ρ → ∃ s ∈ S, ‖x - s‖ < ε) := by
  classical
  set N := ⌊((2 * ρ + ε) / ε) ^ finrank ℝ E⌋₊
  let P : ℕ → Prop := fun k => ∃ S : Finset E, (∀ s ∈ S, ‖s‖ ≤ ρ) ∧ Separated ε S ∧ S.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp [Separated], rfl⟩
  have hbound : ∀ k, P k → k ≤ N := by
    rintro k ⟨S, hS, hsep, rfl⟩
    exact Nat.le_floor (card_le_of_separated μ hε hρ S hS hsep)
  obtain ⟨S, hS, hsep, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) hP0
  refine ⟨S, hS, hsep, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  have hxS : x ∉ S := fun h => by
    have := hcon x h
    rw [sub_self, norm_zero] at this
    linarith
  have hP1 : P (Nat.findGreatest P N + 1) := by
    refine ⟨insert x S, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hx
      · exact hS s hs
    · intro a ha b hb hab
      have ha' := Finset.mem_insert.mp ha
      have hb' := Finset.mem_insert.mp hb
      by_cases hax : a = x <;> by_cases hbx : b = x
      · exact absurd (hax.trans hbx.symm) hab
      · subst hax; exact hcon b (hb'.resolve_left hbx)
      · subst hbx; rw [norm_sub_rev]; exact hcon a (ha'.resolve_left hax)
      · exact hsep a (ha'.resolve_left hax) b (hb'.resolve_left hbx) hab
    · rw [Finset.card_insert_of_notMem hxS, hcard]
  have := Nat.le_findGreatest (hbound _ hP1) hP1
  omega

/-- **Separated nets come with both counts.** -/
theorem exists_counted_net {ρ ε : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ S : Finset E, (∀ s ∈ S, ‖s‖ ≤ ρ) ∧ Separated ε S ∧
      (∀ x : E, ‖x‖ ≤ ρ → ∃ s ∈ S, ‖x - s‖ < ε) ∧
      (ρ / ε) ^ finrank ℝ E ≤ S.card ∧ (S.card : ℝ) ≤ ((2 * ρ + ε) / ε) ^ finrank ℝ E := by
  obtain ⟨S, hS, hsep, hnet⟩ := exists_separated_net μ hε hρ
  refine ⟨S, hS, hsep, hnet, ?_, card_le_of_separated μ hε hρ S hS hsep⟩
  exact card_ge_of_net μ hε hρ S fun x hx => by
    obtain ⟨s, hs, h⟩ := hnet x hx
    exact ⟨s, hs, h.le⟩

end Measured

/-- Choose the Borel Haar measure internally. The net and its two counts only
depend on the norm and real vector-space dimension. -/
theorem exists_finiteDimensional_counted_net
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ ε : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) :
    ∃ S : Finset E, (∀ s ∈ S, ‖s‖ ≤ ρ) ∧ Separated ε S ∧
      (∀ x : E, ‖x‖ ≤ ρ → ∃ s ∈ S, ‖x - s‖ < ε) ∧
      (ρ / ε) ^ finrank ℝ E ≤ S.card ∧ (S.card : ℝ) ≤ ((2 * ρ + ε) / ε) ^ finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact exists_counted_net (E := E) Measure.addHaar hε hρ

end

end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.exists_counted_net
