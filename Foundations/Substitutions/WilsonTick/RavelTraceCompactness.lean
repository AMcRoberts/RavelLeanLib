import Foundations.Substitutions.WilsonTick.RavelTraceHankel

/-!
# Common extraction for time profiles

A countable family can share one regulator subsequence. An eventual local
modulus transfers convergence from rational times to every positive time.
The native Wilson application uses exact odd-time drops.
-/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter Topology Set
open scoped NNReal

noncomputable section

/-- Choose one subsequence for a countable collection of bounded profiles
with an eventual local modulus. The limit is continuous on each domain. -/
theorem extract_trace_profiles {I : Type*} [Countable I]
    (D : I → Set ℝ) (hD : ∀ i, IsOpen (D i)) (A : ℕ → I → ℝ → ℝ)
    (bound : ∀ i x, x ∈ D i → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |A n i x| ≤ C)
    (modulus : ∀ i x, x ∈ D i → ∀ ε > 0, ∃ δ > 0,
      ∀ y ∈ D i, |y - x| < δ → ∀ᶠ n : ℕ in atTop, |A n i y - A n i x| ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : I → ℝ → ℝ,
      (∀ i, ContinuousOn (F i) (D i)) ∧
      (∀ i x, x ∈ D i → Tendsto (fun n => A (φ n) i x) atTop (𝓝 (F i x))) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have existsLimit (i : I) (x : ℝ) (hx : x ∈ D i) :
      ∃ v, Tendsto (fun n => A n i x) (U : Filter ℕ) (𝓝 v) := by
    obtain ⟨C, hC⟩ := bound i x hx
    obtain ⟨v, _, hv⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
      (U.map (fun n => A n i x)) (by
        change Filter.map (fun n => A n i x) (U : Filter ℕ) ≤ 𝓟 (Icc (-C) C)
        rw [le_principal_iff]
        exact Filter.eventually_map.mpr (hU (hC.mono fun _ h => abs_le.mp h)))
    exact ⟨v, hv⟩
  let F (i : I) (x : ℝ) := if hx : x ∈ D i then (existsLimit i x hx).choose else 0
  have hF (i : I) (x : ℝ) (hx : x ∈ D i) :
      Tendsto (fun n => A n i x) (U : Filter ℕ) (𝓝 (F i x)) := by
    simpa only [F, dif_pos hx] using (existsLimit i x hx).choose_spec
  let seq (n : ℕ) (q : I × ℚ) := if (q.2 : ℝ) ∈ D q.1 then A n q.1 q.2 else 0
  let point (q : I × ℚ) := F q.1 q.2
  have hseq : Tendsto seq (U : Filter ℕ) (𝓝 point) := tendsto_pi_nhds.mpr fun q => by
    by_cases hq : (q.2 : ℝ) ∈ D q.1
    · simpa [seq, point, hq] using hF q.1 q.2 hq
    · simp [seq, point, F, hq]
  have hne : NeBot (𝓝 point ⊓ Filter.map seq atTop) :=
    Filter.neBot_of_le (le_inf hseq (Filter.map_mono hU))
  obtain ⟨φ, hφ, hφlimit⟩ := Filter.subseq_tendsto_of_neBot hne
  have hq (i : I) (q : ℚ) (hqmem : (q : ℝ) ∈ D i) :
      Tendsto (fun n => A (φ n) i q) atTop (𝓝 (F i q)) := by
    have h := tendsto_pi_nhds.mp hφlimit (i, q)
    simpa only [Function.comp_apply, seq, point, if_pos hqmem] using h
  have hmod (i : I) (x : ℝ) (hx : x ∈ D i) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ D i, |y - x| < δ →
        |F i y - F i x| ≤ ε ∧ ∀ᶠ n in atTop, |A n i y - A n i x| ≤ ε := by
    obtain ⟨δ, hd, h⟩ := modulus i x hx ε hε
    refine ⟨δ, hd, fun y hy hyx => ?_⟩
    have hest := h y hy hyx
    exact ⟨le_of_tendsto ((hF i y hy).sub (hF i x hx)).abs (hU hest), hest⟩
  refine ⟨φ, hφ, F, ?_, ?_⟩
  · intro i x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hd, hm⟩ := hmod i x hx (ε / 2) (half_pos hε)
    refine ⟨δ, hd, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    exact ((hm y hy hxy).1).trans_lt (half_lt_self hε)
  · intro i x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hd, hm⟩ := hmod i x hx (ε / 4) (by positivity)
    obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp ((hD i).mem_nhds hx)
    let η := min δ r
    have hη : 0 < η := lt_min hd hr
    obtain ⟨q, hqx, hxq⟩ := exists_rat_btwn (show x < x + η by linarith)
    have hqnear : |(q : ℝ) - x| < η := by rw [abs_of_nonneg (sub_nonneg.mpr hqx.le)]; linarith
    have hqD : (q : ℝ) ∈ D i := hrD (Metric.mem_ball.mpr
      ((Real.dist_eq _ _).symm ▸ hqnear.trans_le (min_le_right _ _)))
    obtain ⟨hval, hevent⟩ := hm q hqD (hqnear.trans_le (min_le_left _ _))
    have near := (Metric.tendsto_nhds.mp (hq i q hqD)) (ε / 4) (by positivity)
    filter_upwards [hφ.tendsto_atTop.eventually hevent, near] with n hn hp
    rw [Real.dist_eq] at hp ⊢
    have h1 : |A (φ n) i x - A (φ n) i q| ≤ ε / 4 := by
      rw [abs_sub_comm]
      exact hn
    have h2 := (abs_sub_le (A (φ n) i x) (A (φ n) i q) (F i x)).trans
      (add_le_add le_rfl (abs_sub_le (A (φ n) i q) (F i q) (F i x)))
    linarith

open YangMills

/-- Physical clock of the native odd-time Wilson readout. -/
def oddTraceTime (N k : ℕ) : ℝ := ((2 * k + 1 : ℕ) : ℝ) / ((N : ℝ) + 2)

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
theorem ravel_trace_physical_modulus {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    (Z : ℕ → ℝ) (p : ℕ) (ι : ℕ → ℕ) (hι : Tendsto ι atTop atTop)
    {s t u B : ℝ} (hs0 : 0 < s) (hst : s < min t u)
    (hu : max t u < (p : ℝ) + 1)
    {k j : ℕ → ℕ} (hk : Tendsto (fun N => oddTraceTime (ι N) (k N)) atTop (𝓝 t))
    (hj : Tendsto (fun N => oddTraceTime (ι N) (j N)) atTop (𝓝 u))
    (bound : ∀ᶠ N in atTop,
      Z (ι N) ^ 2 * ravelTwoPoint g slope (ι N) p (2 * oddScale s (ι N) + 1) ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |Z (ι N) ^ 2 * ravelTwoPoint g slope (ι N) p (2 * k N + 1) -
      Z (ι N) ^ 2 * ravelTwoPoint g slope (ι N) p (2 * j N + 1)| ≤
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
  let E (v : ℕ) := Z (ι N) ^ 2 * ravelTwoPoint g slope (ι N) p (2 * v + 1)
  have ord : E (c N) ≤ E (b N) :=
    mul_le_mul_of_nonneg_left (ravel_trace_antitone hs (ι N) p _ _ (hA.trans hAB) hBC hC) (sq_nonneg _)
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
      ravel_trace_index_drop_le hs (ι N) p (Z (ι N)) hA hAB hBC hC
    _ ≤ ((c N - b N : ℕ) : ℝ) / ((b N - a N + 1 : ℕ) : ℝ) * B :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ ≤ _ := by
      rw [oddTraceTime_stepRatio (ι N) _ _ _ hAB hBC, mul_comm]
      exact hrat.le


private theorem profile_modulus_radius {x B ε : ℝ} (hx : 0 < x) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ →
      x / 2 < min x y ∧ B * ((max x y - min x y) / (min x y - x / 2)) ≤ ε / 2 := by
  let δ := min (x / 4) (ε * x / (8 * (B + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hxy := (abs_lt.mp (hy.trans_le (min_le_left _ _))).1
  have hm : 3 * x / 4 ≤ min x y := le_min (by linarith) (by linarith)
  have hs : x / 2 < min x y := by linarith
  refine ⟨hs, ?_⟩
  rw [max_sub_min_eq_abs, ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hs)]
  calc
    _ ≤ B * (ε * x / (8 * (B + 1))) :=
      mul_le_mul_of_nonneg_left (hy.le.trans (min_le_right _ _)) hB
    _ = (ε * x / 8) * (B / (B + 1)) := by
      have hnz : B + 1 ≠ 0 := by positivity
      field_simp
    _ ≤ ε * x / 8 := mul_le_of_le_one_right (by positivity)
      ((div_le_one (show 0 < B + 1 by positivity)).mpr (by linarith))
    _ ≤ ε / 2 * (min x y - x / 2) := by
      have h := mul_le_mul_of_nonneg_left (show x / 4 ≤ min x y - x / 2 by linarith) (half_pos hε).le
      linarith

/-- The renormalized native trace value evaluated at its exact odd index. -/
def ravelTraceSample (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ)
    (N p : ℕ) (s : ℝ) : ℝ :=
  Z N ^ 2 * ravelTwoPoint g slope N p (2 * oddScale s N + 1)

/-- Only the positive-time renormalized Wilson bounds are required here.
The same bound must work for every volume containing the separation. -/
def RavelTraceCutoffBound (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (B : ℝ → ℝ≥0) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᶠ N in atTop, ∀ p : ℕ, s < (p : ℝ) + 1 →
    ravelTraceSample g slope Z N p s ≤ B s

/-- Bounds at the dyadic physical cutoffs suffice for every earlier-time
input in the compactness construction. The comparison uses the exact
ordered odd indices in each lattice volume. -/
theorem ravel_trace_cutoff_of_dyadic {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} (C : ℕ → ℝ≥0)
    (h : ∀ j : ℕ, ∀ᶠ N in atTop, ∀ p : ℕ, (1 / 2 : ℝ) ^ j < (p : ℝ) + 1 →
      ravelTraceSample g slope Z N p ((1 / 2 : ℝ) ^ j) ≤ C j) :
    ∃ B : ℝ → ℝ≥0, RavelTraceCutoffBound g slope Z B := by
  classical
  have time (s : ℝ) (hs0 : 0 < s) : ∃ j : ℕ, (1 / 2 : ℝ) ^ j < s :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hs0)).exists
  let B (s : ℝ) := if hs0 : 0 < s then C (time s hs0).choose else 0
  refine ⟨B, fun s hs0 => ?_⟩
  let j := (time s hs0).choose
  let d := (1 / 2 : ℝ) ^ j
  have hds : d < s := (time s hs0).choose_spec
  have hd : 0 < d := by dsimp [d]; positivity
  let p₀ := ⌊s⌋₊
  have h₀ : s < (p₀ : ℝ) + 1 := Nat.lt_floor_add_one s
  filter_upwards [h j, oddScale_eventually hs0 h₀, oddScale_eventually hd (hds.trans h₀)]
    with N hN hsN hdN
  intro p hp
  have hpp : p₀ ≤ p := Nat.lt_succ_iff.mp ((Nat.floor_lt hs0.le).mpr (by push_cast; exact hp))
  have hidx : oddScale d N ≤ oddScale s N := by
    unfold oddScale
    exact Nat.floor_le_floor (by gcongr)
  have hbound : 2 * oddScale s N + 1 ≤ (p + 1) * (N + 2) :=
    hsN.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hpp))
  have hh := mul_le_mul_of_nonneg_left (ravel_trace_antitone (g := g) hs N p _ _ hdN.1 hidx hbound)
    (sq_nonneg (Z N))
  have cut : ravelTraceSample g slope Z N p s ≤ C j := hh.trans (hN p (hds.trans hp))
  simpa only [B, dif_pos hs0] using cut

/-- Full trace convergence on the family reindexed by `φ`, at every fixed
volume and for every odd sequence approaching the chosen physical time. -/
def TraceMeshLimitsAlong (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (φ : ℕ → ℕ)
    (Gp : ℕ → ℝ → ℝ) : Prop :=
  ∀ p : ℕ, ∀ t : ℝ, 0 < t → t < (p : ℝ) + 1 → ∀ j : ℕ → ℕ,
    Tendsto (fun n => oddTraceTime (φ n) (j n)) atTop (𝓝 t) →
    Tendsto (fun n => Z (φ n) ^ 2 * ravelTwoPoint g slope (φ n) p (2 * j n + 1))
      atTop (𝓝 (Gp p t))

/-- A uniform positive-time bound constructs common mesh limits on a
single reindexed Wilson family. The mesh subsequence is chosen before
any volume order and works for every odd sequence of addresses. -/
theorem ravel_trace_common_mesh_limits {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} {B : ℝ → ℝ≥0} (bound : RavelTraceCutoffBound g slope Z B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gp : ℕ → ℝ → ℝ,
      TraceMeshLimitsAlong g slope Z φ Gp ∧
      (∀ (p : ℕ) (t : ℝ), 0 < t → t < (p : ℝ) + 1 → 0 ≤ Gp p t ∧ Gp p t ≤ B t) ∧
      (∀ (p : ℕ) (s t u : ℝ), 0 < s → s < min t u → max t u < (p : ℝ) + 1 →
        |Gp p t - Gp p u| ≤ (B s : ℝ) * ((max t u - min t u) / (min t u - s))) := by
  let D (p : ℕ) := Ioo (0 : ℝ) ((p : ℝ) + 1)
  let A := ravelTraceSample g slope Z
  have hbound (p : ℕ) (t : ℝ) (ht : t ∈ D p) :
      ∃ C : ℝ, ∀ᶠ N in atTop, |A N p t| ≤ C := by
    refine ⟨B t, ?_⟩
    filter_upwards [bound t ht.1, oddScale_eventually ht.1 ht.2] with N hN htime
    have hnon : 0 ≤ A N p t :=
      mul_nonneg (sq_nonneg _) (ravel_trace_positive hs N p _ htime.1
        (by have := htime.2; have := htime.1; omega))
    rw [abs_of_nonneg hnon]
    exact hN p ht.2
  have hmod (p : ℕ) (x : ℝ) (hx : x ∈ D p) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ D p, |y - x| < δ → ∀ᶠ n in atTop, |A n p y - A n p x| ≤ ε := by
    let s := x / 2
    have hs0 : 0 < s := half_pos hx.1
    have hsp : s < (p : ℝ) + 1 := (half_lt_self hx.1).trans hx.2
    obtain ⟨δ, hd, h⟩ := profile_modulus_radius hx.1 (B s).2 hε
    refine ⟨δ, hd, fun y hy hnear => ?_⟩
    obtain ⟨hbefore, hpay⟩ := h y hnear
    have hu : max y x < (p : ℝ) + 1 := max_lt hy.2 hx.2
    have before : s < min y x := by rw [min_comm]; exact hbefore
    have hpay' : (B s : ℝ) * ((max y x - min y x) / (min y x - s)) ≤ ε / 2 := by
      rw [min_comm, max_comm]
      exact hpay
    exact (ravel_trace_physical_modulus hs Z p id tendsto_id hs0 before hu
      (oddScale_tendsto hy.1.le) (oddScale_tendsto hx.1.le)
      ((bound s hs0).mono fun N hN => hN p hsp) (half_pos hε)).mono
      fun N hn => hn.trans ((add_le_add hpay' (le_refl (ε / 2))).trans_eq (by ring))
  obtain ⟨φ, hφ, Gp, _, hφG⟩ := extract_trace_profiles D (fun _ => isOpen_Ioo) A hbound hmod
  have hfloor (p : ℕ) (t : ℝ) (ht : 0 < t) (hp : t < (p : ℝ) + 1) :
      Tendsto (fun n => A (φ n) p t) atTop (𝓝 (Gp p t)) := hφG p t ⟨ht, hp⟩
  have boundAt (s : ℝ) (hs0 : 0 < s) (p : ℕ) (hp : s < (p : ℝ) + 1) :
      ∀ᶠ n in atTop, A (φ n) p s ≤ B s :=
    hφ.tendsto_atTop.eventually ((bound s hs0).mono fun _ h => h p hp)
  refine ⟨φ, hφ, Gp, ?_, ?_, ?_⟩
  · intro p t ht hp j hj
    let val (n : ℕ) := Z (φ n) ^ 2 * ravelTwoPoint g slope (φ n) p (2 * j n + 1)
    have hfloorTime : Tendsto (fun n => oddTraceTime (φ n) (oddScale t (φ n))) atTop (𝓝 t) :=
      (oddScale_tendsto ht.le).comp hφ.tendsto_atTop
    let s := t / 2
    have hs0 : 0 < s := half_pos ht
    have hsp : s < (p : ℝ) + 1 := (half_lt_self ht).trans hp
    have close : Tendsto (fun n => val n - A (φ n) p t) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h := ravel_trace_physical_modulus hs Z p φ hφ.tendsto_atTop hs0
        (show s < min t t by rw [min_self]; exact half_lt_self ht)
        (show max t t < (p : ℝ) + 1 by rwa [max_self])
        hj hfloorTime (boundAt s hs0 p hsp) (half_pos hε)
      apply h.mono
      intro n hn
      simp only [max_self, min_self, sub_self, zero_div, mul_zero, zero_add] at hn
      simpa only [Real.dist_eq, sub_zero, val, A, ravelTraceSample] using hn.trans_lt (half_lt_self hε)
    simpa only [zero_add, sub_add_cancel] using close.add (hfloor p t ht hp)
  · intro p t ht hp
    refine ⟨ge_of_tendsto (hfloor p t ht hp) ?_, le_of_tendsto (hfloor p t ht hp) (boundAt t ht p hp)⟩
    exact hφ.tendsto_atTop.eventually ((oddScale_eventually ht hp).mono fun N h =>
      mul_nonneg (sq_nonneg _) (ravel_trace_positive hs N p _ h.1 (by have := h.2; have := h.1; omega)))
  · intro p s t u hs0 hst hu
    have ht : 0 < t := hs0.trans (hst.trans_le (min_le_left _ _))
    have ht' : 0 < u := hs0.trans (hst.trans_le (min_le_right _ _))
    have hp := (le_max_left t u).trans_lt hu
    have hp' := (le_max_right t u).trans_lt hu
    have hsp : s < (p : ℝ) + 1 := hst.trans (min_le_max.trans_lt hu)
    have hlo := (hfloor p t ht hp).sub (hfloor p u ht' hp')
    have hbound (ε : ℝ) (hε : 0 < ε) :
        |Gp p t - Gp p u| ≤ (B s : ℝ) * ((max t u - min t u) / (min t u - s)) + ε :=
      le_of_tendsto hlo.abs (ravel_trace_physical_modulus hs Z p φ hφ.tendsto_atTop hs0
        hst hu ((oddScale_tendsto ht.le).comp hφ.tendsto_atTop)
        ((oddScale_tendsto ht'.le).comp hφ.tendsto_atTop) (boundAt s hs0 p hsp) hε)
    by_contra! hx
    let ε := (|Gp p t - Gp p u| - (B s : ℝ) * ((max t u - min t u) / (min t u - s))) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hx)
    have := hbound ε hε
    dsimp [ε] at this
    linarith

/-- The same positive-time bounds give the second extraction along any
increasing volume order. The first mesh choice is shared by all orders. -/
theorem ravel_trace_common_mesh_and_volume_limits {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} {B : ℝ → ℝ≥0} (bound : RavelTraceCutoffBound g slope Z B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gp : ℕ → ℝ → ℝ,
      TraceMeshLimitsAlong g slope Z φ Gp ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : ℝ → ℝ,
        ∀ t : ℝ, 0 < t → Tendsto (fun n => Gp (p (q n)) t) atTop (𝓝 (G t)) := by
  obtain ⟨φ, hφ, Gp, hMesh, hBounds, hMod⟩ := ravel_trace_common_mesh_limits hs bound
  refine ⟨φ, hφ, Gp, hMesh, fun p hp => ?_⟩
  let domain : Unit → Set ℝ := fun _ => Ioi 0
  let A (n : ℕ) (_ : Unit) (t : ℝ) := Gp (p n) t
  have large (x : ℝ) : ∀ᶠ n in atTop, x < (p n : ℝ) + 1 :=
    ((tendsto_natCast_atTop_atTop.comp hp.tendsto_atTop).eventually_gt_atTop x).mono
      fun n h => by change x < (p n : ℝ) at h; linarith
  have hbound (i : Unit) (t : ℝ) (ht : t ∈ domain i) :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |A n i t| ≤ C := by
    refine ⟨B t, (large t).mono fun n h => ?_⟩
    have hb := hBounds (p n) t ht h
    change |Gp (p n) t| ≤ _
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hmod (i : Unit) (x : ℝ) (hx : x ∈ domain i) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ y ∈ domain i, |y - x| < δ →
        ∀ᶠ n : ℕ in atTop, |A n i y - A n i x| ≤ ε := by
    have hx0 : 0 < x := hx
    obtain ⟨δ, hδ, h⟩ := profile_modulus_radius hx0 (B (x/2)).2 hε
    refine ⟨δ, hδ, fun y _ hy => (large (max x y)).mono fun n hn => ?_⟩
    obtain ⟨hlo, hhi⟩ := h y hy
    change |Gp (p n) y - Gp (p n) x| ≤ ε
    rw [abs_sub_comm]
    exact ((hMod (p n) (x/2) x y (half_pos hx0) hlo hn).trans hhi).trans (half_lt_self hε).le
  obtain ⟨q, hq, F, _, hF⟩ := extract_trace_profiles domain (fun _ => isOpen_Ioi) A hbound hmod
  exact ⟨q, hq, F Unit.unit, fun t ht => hF Unit.unit t ht⟩


/-- Construct the native time kernels and their Laplace measures from
positive-time Wilson bounds. A common mesh is chosen before the volume
order. Every chosen volume limit uses the connected native insertion. -/
theorem ravel_trace_laplace_of_cutoff_bound {g : GaugeGroup} {slope : ℝ} (hs : 0 ≤ slope)
    {Z : ℕ → ℝ} {B : ℝ → ℝ≥0} (bound : RavelTraceCutoffBound g slope Z B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gp : ℕ → ℝ → ℝ,
      TraceMeshLimitsAlong g slope Z φ Gp ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : ℝ → ℝ,
        (∀ t : ℝ, 0 < t → Tendsto (fun n => Gp (p (q n)) t) atTop (𝓝 (G t))) ∧
        ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
          ∀ t, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) =
            ENNReal.ofReal (G t) := by
  obtain ⟨φ, hφ, Gp, hMesh, hv⟩ := ravel_trace_common_mesh_and_volume_limits hs bound
  have floorLimit (k : ℕ) (t : ℝ) (ht : 0 < t) (hk : t < (k : ℝ) + 1) :
      Tendsto (fun n => ravelTraceSample g slope Z (φ n) k t) atTop (𝓝 (Gp k t)) :=
    hMesh k t ht hk (fun n => oddScale t (φ n)) ((oddScale_tendsto ht.le).comp hφ.tendsto_atTop)
  have gp0 (k : ℕ) (t : ℝ) (ht : 0 < t) (hk : t < (k : ℝ) + 1) : 0 ≤ Gp k t := by
    apply ge_of_tendsto (floorLimit k t ht hk)
    have h : ∀ᶠ N : ℕ in atTop, 0 ≤ ravelTraceSample g slope Z N k t :=
      (oddScale_eventually ht hk).mono fun N h =>
        mul_nonneg (sq_nonneg _) (ravel_trace_positive hs N k _ h.1
          (by have := h.2; have := h.1; omega))
    exact hφ.tendsto_atTop.eventually h
  have gpOrder (k : ℕ) (s t : ℝ) (hs0 : 0 < s) (hst : s ≤ t) (hk : t < (k : ℝ) + 1) :
      Gp k t ≤ Gp k s := by
    have ht0 := hs0.trans_le hst
    apply le_of_tendsto_of_tendsto (floorLimit k t ht0 hk)
      (floorLimit k s hs0 (hst.trans_lt hk))
    have h : ∀ᶠ N : ℕ in atTop, ravelTraceSample g slope Z N k t ≤ ravelTraceSample g slope Z N k s := by
      filter_upwards [oddScale_eventually hs0 (hst.trans_lt hk), oddScale_eventually ht0 hk] with N ha hb
      have hindex : oddScale s N ≤ oddScale t N := by
        unfold oddScale
        exact Nat.floor_le_floor (by gcongr)
      exact mul_le_mul_of_nonneg_left (ravel_trace_antitone hs N k _ _ ha.1 hindex hb.2) (sq_nonneg _)
    exact hφ.tendsto_atTop.eventually h
  refine ⟨φ, hφ, Gp, hMesh, fun p hp => ?_⟩
  obtain ⟨q, hq, G, hV⟩ := hv p hp
  refine ⟨q, hq, G, hV, ?_⟩
  let o := p ∘ q
  have ho : Tendsto o atTop atTop := (hp.comp hq).tendsto_atTop
  have large (t : ℝ) : ∀ᶠ n : ℕ in atTop, t < (o n : ℝ) + 1 :=
    ((tendsto_natCast_atTop_atTop.comp ho).eventually_gt_atTop t).mono
      fun n hn => by change t < (o n : ℝ) at hn; linarith
  refine trace_kernel_laplace_measure G ?_ ?_ ?_
  · intro t ht
    exact ge_of_tendsto (hV t ht) ((large t).mono fun n hn => gp0 (o n) t ht hn)
  · intro s hs0 t ht hst
    exact le_of_tendsto_of_tendsto (hV t ht) (hV s hs0)
      ((large t).mono fun n hn => gpOrder (o n) s t hs0 hst hn)
  · intro s h hs0 hh n k v
    let T (i : Fin k) := (s + (n : ℝ) * h) / 2 + (i.val : ℝ) * h
    have hT (i : Fin k) : 0 < T i := by dsimp [T]; positivity
    have pos := ravel_volume_trace_hankel_nonneg_along hs hφ.tendsto_atTop ho hMesh hV T v hT
    have eq (i j : Fin k) : T i + T j = s + ((n + i.val + j.val : ℕ) : ℝ) * h := by
      dsimp [T]
      push_cast
      ring
    simpa only [eq] using pos


end

end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_common_mesh_and_volume_limits
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_laplace_of_cutoff_bound
#print axioms Foundations.Substitutions.WilsonTick.ravel_trace_cutoff_of_dyadic
