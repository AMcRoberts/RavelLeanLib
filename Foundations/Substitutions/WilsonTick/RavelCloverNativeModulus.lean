import Foundations.Substitutions.WilsonTick.RavelCloverNativeConvergence

/-! # Time regularity at the retained clover normalization -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

/-- A nonnegative sequence with decreasing forward drops has the following
interior modulus. Both factors count exact steps in the sequence. -/
private theorem trace_index_drop_of_convex (f : ℕ → ℝ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (hnonneg : ∀ j, a ≤ j → j ≤ c → 0 ≤ f j)
    (hconv : ∀ j, a ≤ j → j + 2 ≤ c →
      f (j + 1) - f (j + 2) ≤ f j - f (j + 1)) :
    f b - f c ≤ ((c - b : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) * f a := by
  rcases hbc.eq_or_lt with rfl | hbc
  · simp
  let d (j : ℕ) := f j - f (j + 1)
  have order (i j : ℕ) (hai : a ≤ i) (hij : i ≤ j) (hj : j < c) : d j ≤ d i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction k with
    | zero => simp
    | succ k ih =>
      have step : d (i + k + 1) ≤ d (i + k) := hconv (i + k) (by omega) (by omega)
      exact step.trans (ih (by omega) (by omega))
  have telescope (i k : ℕ) : (∑ j ∈ Finset.range k, d (i + j)) = f i - f (i + k) := by
    have e := Finset.sum_range_sub' (fun j => f (i + j)) k
    simpa only [d, Nat.add_zero, Nat.add_assoc] using e
  have card : 0 < ((b - a + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (b - a)
  have average : d b ≤ f a / ((b - a + 1 : ℕ) : ℝ) := by
    apply (le_div_iff₀ card).mpr
    calc
      _ = ∑ j ∈ Finset.range (b - a + 1), d b := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ Finset.range (b - a + 1), d (a + j) :=
        Finset.sum_le_sum fun j hj => order (a + j) b (by omega)
          (by have := Finset.mem_range.mp hj; omega) hbc
      _ = f a - f (a + (b - a + 1)) := telescope a _
      _ ≤ f a := sub_le_self _ (hnonneg _ (by omega) (by omega))
  calc
    f b - f c = ∑ j ∈ Finset.range (c - b), d (b + j) := by
      rw [telescope, Nat.add_sub_of_le hbc.le]
    _ ≤ ∑ _j ∈ Finset.range (c - b), d b :=
      Finset.sum_le_sum fun j hj => order b (b + j) hab (by omega)
        (by have := Finset.mem_range.mp hj; omega)
    _ = ((c - b : ℕ) : ℝ) * d b := by simp [nsmul_eq_mul]
    _ ≤ ((c - b : ℕ) : ℝ) * (f a / ((b - a + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left average (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Positive-time regularity of the actual Wilson trace samples. The earliest
sample pays for the change between two later odd-time samples. -/
theorem index_drop (hs : 0 ≤ slope)
    (N p : ℕ) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hc : 2 * c + 1 ≤ (p + 1) * (N + 2)) :
    read g slope N p (2 * b + 1) -
      read g slope N p (2 * c + 1) ≤
      ((c - b : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) *
        (read g slope N p (2 * a + 1)) := by
  let f (j : ℕ) := read g slope N p (2 * j + 1)
  have nonneg (j : ℕ) (hj : a ≤ j) (hjc : j ≤ c) : 0 ≤ f j :=
    (read_order (g := g) hs N p ha hj (by omega)).1
  have convex (j : ℕ) (hj : a ≤ j) (hjc : j + 2 ≤ c) :
      f (j + 1) - f (j + 2) ≤ f j - f (j + 1) := by
    let C := ravelWilsonFamily g slope
    have : IsProbabilityMeasure C.haar := C.probability
    have : C.haar.IsHaarMeasure := C.invariantHaar
    have hlog := CloverSplit.corr_convex true C.haar (ravel_lattice_even (g := g) slope N p)
      (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) (i := j) (j := j+2)
      (by omega) (by omega) (by omega) (by omega)
    dsimp only at hlog
    rw [show j + (j + 2) + 1 = 2 * (j + 1) + 1 by omega] at hlog
    have hlog' : f (j+1)^2 ≤ f j * f (j+2) := by
      unfold f read
      rw [mul_pow,mul_mul_mul_comm (_^2) _ (_^2),← sq]
      exact mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    have hsum : 0 ≤ f j + f (j + 2) := add_nonneg (nonneg j hj (by omega))
      (nonneg (j + 2) (by omega) hjc)
    have sq : (2 * f (j + 1)) ^ 2 ≤ (f j + f (j + 2)) ^ 2 := by
      nlinarith [sq_nonneg (f j - f (j + 2))]
    have := (sq_le_sq₀ (mul_nonneg (by norm_num) (nonneg (j + 1) (by omega) (by omega)))
      hsum).mp sq
    linarith
  exact trace_index_drop_of_convex f hab hbc nonneg convex
private theorem oddTraceTime_strictMono (N : ℕ) : StrictMono (oddTraceTime N) := by
  intro a b hab
  unfold oddTraceTime
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast (show 2 * a + 1 < 2 * b + 1 by omega)

private theorem oddTraceTime_stepRatio (N a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((c - b : ℕ) : ℝ) / ((b - a + 1 : ℕ) : ℝ) =
      (oddTraceTime N c - oddTraceTime N b) /
        (oddTraceTime N b - oddTraceTime N a + 2 / ((N : ℝ) + 2)) := by
  unfold oddTraceTime
  push_cast [Nat.cast_sub hbc, Nat.cast_sub hab]
  have hN : 0 < (N : ℝ) + 2 := by positivity
  have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hba' : 0 < (b : ℝ) - a + 1 := by linarith
  rw [← sub_div, ← sub_div, ← add_div]
  have h₁ : 2 * (c : ℝ) + 1 - (2 * (b : ℝ) + 1) = 2 * (c - b : ℝ) := by ring
  have h₂ : 2 * (b : ℝ) + 1 - (2 * (a : ℝ) + 1) + 2 = 2 * (b - a + 1 : ℝ) := by ring
  rw [h₁, h₂]
  field_simp

/-- An earlier physical-time bound pays for the change between any two
later native samples, including two sequences approaching the same time. -/
theorem physical_modulus (hs : 0 ≤ slope)
    (p : ℕ) (ι : ℕ → ℕ) (hι : Tendsto ι atTop atTop)
    {s t u B : ℝ} (hs0 : 0 < s) (hst : s < min t u)
    (hu : max t u < (p : ℝ) + 1)
    {k j : ℕ → ℕ} (hk : Tendsto (fun N => oddTraceTime (ι N) (k N)) atTop (𝓝 t))
    (hj : Tendsto (fun N => oddTraceTime (ι N) (j N)) atTop (𝓝 u))
    (bound : ∀ᶠ N in atTop,
      read g slope (ι N) p (2 * oddScale s (ι N) + 1) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |read g slope (ι N) p (2 * k N + 1) -
      read g slope (ι N) p (2 * j N + 1)| ≤
        B * ((max t u - min t u) / (min t u - s)) + ε := by
  let a (N : ℕ) := oddScale s (ι N)
  let b (N : ℕ) := min (k N) (j N)
  let c (N : ℕ) := max (k N) (j N)
  have hb (N : ℕ) : oddTraceTime (ι N) (b N) =
      min (oddTraceTime (ι N) (k N)) (oddTraceTime (ι N) (j N)) :=
    (oddTraceTime_strictMono (ι N)).monotone.map_min
  have hc (N : ℕ) : oddTraceTime (ι N) (c N) =
      max (oddTraceTime (ι N) (k N)) (oddTraceTime (ι N) (j N)) :=
    (oddTraceTime_strictMono (ι N)).monotone.map_max
  have hLa : Tendsto (fun N => oddTraceTime (ι N) (a N)) atTop (𝓝 s) := (oddScale_tendsto hs0.le).comp hι
  have hLb : Tendsto (fun N => oddTraceTime (ι N) (b N)) atTop (𝓝 (min t u)) := by
    simpa only [hb] using hk.min hj
  have hLc : Tendsto (fun N => oddTraceTime (ι N) (c N)) atTop (𝓝 (max t u)) := by
    simpa only [hc] using hk.max hj
  have before : ∀ᶠ N in atTop, a N ≤ b N :=
    (hLa.eventually_lt hLb hst).mono fun N h => ((oddTraceTime_strictMono (ι N)).lt_iff_lt.mp h).le
  have valid : ∀ᶠ N in atTop, 2 * c N + 1 ≤ (p + 1) * (ι N + 2) := by
    filter_upwards [hLc.eventually (gt_mem_nhds hu)] with N h
    have h' := (div_lt_iff₀ (show 0 < (ι N : ℝ) + 2 by positivity)).mp h
    exact_mod_cast h'.le
  have start : ∀ᶠ N in atTop, 1 ≤ a N :=
    hι.eventually ((oddScale_eventually hs0 (hst.trans ((min_le_max : min t u ≤ max t u).trans_lt hu))).mono
      fun _ h => h.1)
  have hinv' : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hinv : Tendsto (fun N : ℕ => 2 / ((ι N : ℝ) + 2)) atTop (𝓝 0) := hinv'.comp hι
  have hratio : Tendsto (fun N => (oddTraceTime (ι N) (c N) - oddTraceTime (ι N) (b N)) /
      (oddTraceTime (ι N) (b N) - oddTraceTime (ι N) (a N) + 2 / ((ι N : ℝ) + 2))) atTop
      (𝓝 ((max t u - min t u) / (min t u - s))) := by
    have hden : Tendsto (fun N => oddTraceTime (ι N) (b N) -
        oddTraceTime (ι N) (a N) + 2 / ((ι N : ℝ) + 2)) atTop (𝓝 (min t u - s)) := by
      simpa only [add_zero] using (hLb.sub hLa).add hinv
    change Tendsto ((fun N => oddTraceTime (ι N) (c N) - oddTraceTime (ι N) (b N)) /
        (fun N => oddTraceTime (ι N) (b N) - oddTraceTime (ι N) (a N) + 2 / ((ι N : ℝ) + 2)))
      atTop _
    exact (hLc.sub hLb).div hden (sub_pos.mpr hst).ne'
  have hr := (hratio.const_mul B).eventually (gt_mem_nhds
    (show B * ((max t u - min t u) / (min t u - s)) <
      B * ((max t u - min t u) / (min t u - s)) + ε by linarith))
  filter_upwards [before, valid, start, bound, hr] with N hAB hC hA hN hrat
  have hBC : b N ≤ c N := min_le_max
  let E (v : ℕ) := read g slope (ι N) p (2 * v + 1)
  have ord : E (c N) ≤ E (b N) :=
    (read_order (g := g) hs (ι N) p (hA.trans hAB) hBC hC).2
  have exactAbs : |E (k N) - E (j N)| = E (b N) - E (c N) := by
    by_cases h : k N ≤ j N
    · simpa [b, c, min_eq_left h, max_eq_right h] using abs_of_nonneg (sub_nonneg.mpr ord)
    · have h' := le_of_not_ge h
      rw [abs_sub_comm]
      simpa [b, c, min_eq_right h', max_eq_left h'] using abs_of_nonneg (sub_nonneg.mpr ord)
  change |E (k N) - E (j N)| ≤ _
  rw [exactAbs]
  calc
    _ ≤ ((c N - b N : ℕ) : ℝ) / ((b N - a N + 1 : ℕ) : ℝ) * E (a N) :=
      index_drop hs (ι N) p hA hAB hBC hC
    _ ≤ ((c N - b N : ℕ) : ℝ) / ((b N - a N + 1 : ℕ) : ℝ) * B :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ _ := by
      rw [oddTraceTime_stepRatio (ι N) _ _ _ hAB hBC, mul_comm]
      exact hrat.le

theorem cutoff (hg : g.IsSimple) (hs : 0 < slope) (s : ℝ) (h0 : 0 < s) :
    ∀ᶠ N in atTop, ∀ p : ℕ, s < (p:ℝ)+1 →
      |read g slope N p (oddAddress N s)| ≤ traceCap s := by
  let r := min s traceRadius
  have hr : 0 < r := lt_min h0 radius_pos
  have hr1 : r < 1 := (min_le_right _ _).trans_lt radius_lt
  let p₀ := ⌊s⌋₊
  have h₀ : s < (p₀ : ℝ)+1 := Nat.lt_floor_add_one s
  filter_upwards [scale_exact hg hs,oddScale_eventually h0 h₀,
    oddScale_eventually hr (p := 0) (by simpa using hr1)] with N h a b
  intro p hp
  have hpp : p₀ ≤ p := Nat.lt_succ_iff.mp ((Nat.floor_lt h0.le).mpr (by push_cast; exact hp))
  have hidx : oddScale r N ≤ oddScale s N :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by norm_num))
  have fit := a.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hpp))
  have u := read_order (g := g) hs.le N p b.1 hidx fit
  rw [oddAddress,abs_of_nonneg u.1]
  apply u.2.trans
  rw [traceCap_eq h0,← one_div,le_div_iff₀ (zoomWeight_pos hr hr1),mul_comm]
  exact (h p).1 r hr (min_le_right _ _) b.1

end
end Foundations.Substitutions.WilsonTick.CloverNative
