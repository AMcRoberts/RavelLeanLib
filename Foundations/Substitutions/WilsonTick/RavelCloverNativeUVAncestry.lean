import Foundations.Substitutions.WilsonTick.RavelCloverNativeJointExistence

/-! # Charging an unmatched energy interval to its first level

The energy threshold at level j is (8 - 2/log(j+1)) (j+1).
The next threshold adds at most ten units. Each such increment can
be charged only until the first time the tilted mean covers it. This
gives a bound for the whole refinement from the sum of physical waiting
lengths, without a common bound on the number of steps.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ} {i j k : ℕ}

def threshold (j : ℕ) := targetMean j / radius j
def speed (ρ : Measure ℝ) (j : ℕ) := mean ρ (radius j)
def tick (j : ℕ) := radius j - radius (j+1)

theorem tick_eq (j : ℕ) : tick j = radius j*radius (j+1) := by
  unfold tick radius
  push_cast
  field_simp
  ring

theorem tick_pos (j : ℕ) : 0 < tick j := by
  rw [tick_eq]
  exact mul_pos (radius_positive j) (radius_positive _)

theorem monotone_speed (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) :
    Monotone (speed ρ) := by
  by_cases h : ρ = 0
  · intro j k _
    simp [h,speed,mean,energyRead]
  intro j k le
  exact mean_order cut hn h (radius_positive k) (radius_anti le)

theorem entry_cost (fit : radius j ≤ traceRadius) :
    threshold (j+1) ≤ threshold j + 10 := by
  have h := depth_price fit (Nat.le_succ j)
  have a := radius_positive j
  have b := radius_positive (j+1)
  have e : lag j (j+1) = radius (j+1) := by
    rw [lag_eq]; push_cast; ring
  rw [e] at h
  rw [threshold,threshold,div_le_iff₀ b]
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem charge_step (fit : radius j ≤ traceRadius) :
    shortfall ρ j ≤ tick j * max 0 (threshold (j+1)-speed ρ j) := by
  have p := tick_pos j
  have b : clockPrice j ≤ tick j * threshold (j+1) := by
    rw [tick_eq,threshold,mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',mul_comm]
    exact clock_upper fit
  apply max_le (mul_nonneg p.le (le_max_left _ _))
  change clockPrice j - tick j * speed ρ j ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) p.le)
  rw [mul_sub]
  linarith only [b]

/-- The initial threshold and every subsequent increment have a clearing
time. The cost records physical time, so large tick delays are permitted. -/
structure Clearance (ρ : Measure ℝ) (i : ℕ) where
  finish : ℕ → ℕ
  later : ∀ j, j ≤ finish j
  paid : ∀ j, threshold (i+j+1) ≤ speed ρ (i+finish j)
  finite : Summable (fun j => radius (i+j)-radius (i+finish j))

namespace Clearance
variable (P : Clearance ρ i)

def live (j k : ℕ) : ℝ := if j ≤ k ∧ k < P.finish j then 1 else 0

theorem live_nn (j k) : 0 ≤ P.live j k := by unfold live; split <;> norm_num

theorem lag_cost (j K : ℕ) :
    (∑ k ∈ Finset.range K, tick (i+k)*P.live j k) ≤
      radius (i+j)-radius (i+P.finish j) := by
  let S := (Finset.range K).filter (fun k => j ≤ k ∧ k < P.finish j)
  have sub : S ⊆ Finset.Ico j (P.finish j) :=
    fun _ h => Finset.mem_Ico.mpr (Finset.mem_filter.mp h).2
  have e : (∑ k ∈ Finset.range K, tick (i+k)*P.live j k) =
      ∑ k ∈ S, tick (i+k) := by
    simp [S,Finset.sum_filter,live]
  rw [e]
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => (tick_pos (i+k)).le)).trans
  rw [Finset.sum_Ico_eq_sub (fun k => tick (i+k)) (P.later j)]
  have full (n : ℕ) : ∑ k ∈ Finset.range n, tick (i+k) = radius i-radius (i+n) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) n
  rw [full,full]
  exact le_of_eq (by ring)

def initial (ρ : Measure ℝ) (i : ℕ) := max 0 (threshold i-speed ρ i)

/-- Unmatched parents are charged once. The only new charge is the
threshold increment at the new cut. -/
theorem ancestry (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    max 0 (threshold (i+k+1) - speed ρ (i+k)) ≤
      initial ρ i + 10 * ∑ j ∈ Finset.range (k+1), P.live j k := by
  have mono := monotone_speed cut hn
  have step (n : ℕ) (nk : n ≤ k+1) :
      threshold (i+n) - speed ρ (i+k) ≤ initial ρ i +
      10 * ∑ j ∈ Finset.range n, P.live j k := by
    induction n with
    | zero =>
      rw [Nat.add_zero,Finset.sum_range_zero,mul_zero,add_zero]
      unfold initial
      apply le_trans _ (le_max_right _ _)
      linarith only [mono (Nat.le_add_right i k)]
    | succ n ih =>
      by_cases done : P.finish n ≤ k
      · have g := (P.paid n).trans (mono (Nat.add_le_add_left done i))
        rw [← Nat.add_assoc]
        exact (sub_nonpos.mpr g).trans (add_nonneg (le_max_left _ _)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => P.live_nn j k)))
      have one : P.live n k = 1 := if_pos ⟨by omega,by omega⟩
      rw [← Nat.add_assoc,Finset.sum_range_succ,one]
      linarith only [entry_cost ((radius_anti (Nat.le_add_right i n)).trans fit),ih (by omega)]
  apply max_le (add_nonneg (le_max_left _ _) (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun j _ => P.live_nn j k)))
  simpa only [initial,Nat.add_assoc] using step (k+1) le_rfl

def total (P : Clearance ρ i) :=
  radius i * initial ρ i + 10 * ∑' j, (radius (i+j)-radius (i+P.finish j))

theorem cumulative (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (fit : radius i ≤ traceRadius) (K : ℕ) :
    (∑ k ∈ Finset.range K, shortfall ρ (i+k)) ≤ P.total := by
  have each (k : ℕ) (hk : k ∈ Finset.range K) :
      shortfall ρ (i+k) ≤ tick (i+k)*initial ρ i +
        10*(∑ j ∈ Finset.range K, tick (i+k)*P.live j k) := by
    have grow := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show k+1 ≤ K from Finset.mem_range.mp hk))
      (fun j _ _ => P.live_nn j k)
    apply (charge_step ((radius_anti (Nat.le_add_right i k)).trans fit)).trans
    rw [← Finset.mul_sum,mul_left_comm (10:ℝ) (tick _),← mul_add]
    exact mul_le_mul_of_nonneg_left ((P.ancestry cut hn fit k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left grow (by norm_num)))) (tick_pos _).le
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_comm]
  unfold total
  apply add_le_add
  · have full : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
      simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
    rw [full]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (radius_positive _).le) (le_max_left _ _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.sum_le_sum (fun j _ => P.lag_cost j K)).trans (P.finite.sum_le_tsum _
    (fun j _ => sub_nonneg.mpr (radius_anti (Nat.add_le_add_left (P.later j) i))))

theorem positive (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (fit : radius i ≤ traceRadius) :
    ∃ A : ℝ, UVRead G A ∧ 0 < tilt ρ i * Real.exp (-P.total) ∧
      tilt ρ i * Real.exp (-P.total) ≤ A := by
  have H := R
  obtain ⟨cut,hn,_⟩ := H
  have b := P.cumulative cut hn fit
  have summ := summable_of_sum_range_le (fun k =>
    show 0 ≤ shortfall ρ (i+k) from le_max_left _ _) b
  have cap := le_of_tendsto summ.hasSum.tendsto_sum_nat (Eventually.of_forall b)
  obtain ⟨A,_,law,lo,hi⟩ := positive_of_shortfall hg hs L R fit summ
  have p := pos_of_mul_pos_left lo (Real.exp_pos _).le
  exact ⟨A,law,mul_pos p (Real.exp_pos _),
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg cap)) p.le).trans hi⟩

end Clearance
end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.SpectralBalance.Clearance.positive

