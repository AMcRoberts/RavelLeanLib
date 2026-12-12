import Foundations.Spectral.PhysicalTimeDecay
import Foundations.Spectral.PersistentCarrier

/-! Unified carrier-exclusion and blocked-contraction core.

This module factors out the common proof spine shared by:
1. Irreducible Pisot dynamics (`UnmatchedDecay`, `RecurrentLoops`, `NoRealTrap`):
   blocked unmatched-tile contraction (`β > 1`) and unbounded-length collar
   annihilation against a cyclic spanning orbit.
2. SU(2) Wilson transfer dynamics (`CarrierLoss`, `LongStrip`, `PairLift`,
   `PairDirichlet`): blocked physical-time decay (`β = 1`), discrete strip
   collar cancellation, and mass-gap/spectral-interval exclusion from uniform
   block coercivity. -/

namespace Foundations.Spectral.UnifiedCarrierGap

open MeasureTheory Filter

section BlockedScale

/-- Abstract blocked-contraction package at scale `β > 0`.

In Pisot dynamics, `u k` is the total length of unmatched tiles at depth `k`
with `β > 1` and `q = max (1 - δ / β^K) 0`.
In Wilson transfer dynamics, `u j` is an antitone surviving mass or squared
observable norm with `β = 1` and `q = exp (-m * T)` (or the finite-cutoff
Doeblin factor). -/
structure BlockedScaleSystem (u : ℕ → ℝ) (β : ℝ) (K : ℕ) (q : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  beta_pos : 0 < β
  block_pos : 0 < K
  q_nonneg : 0 ≤ q
  step_grow : ∀ k r, u (k + r) ≤ β ^ r * u k
  block_drop : ∀ j, u (j * K + K) ≤ q * β ^ K * u (j * K)

namespace BlockedScaleSystem

theorem block_bound {u : ℕ → ℝ} {β : ℝ} {K : ℕ} {q : ℝ}
    (sys : BlockedScaleSystem u β K q) (j : ℕ) :
    u (j * K) ≤ q ^ j * β ^ (j * K) * u 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_mul, one_mul]
    have hK := pow_pos sys.beta_pos K
    calc
      u (j * K + K) ≤ q * β ^ K * u (j * K) := sys.block_drop j
      _ ≤ (q * β ^ K) * (q ^ j * β ^ (j * K) * u 0) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg sys.q_nonneg hK.le)
      _ = q ^ (j + 1) * β ^ (j * K + K) * u 0 := by
        rw [pow_succ, pow_add]; ring

theorem bound {u : ℕ → ℝ} {β : ℝ} {K : ℕ} {q : ℝ}
    (sys : BlockedScaleSystem u β K q) (j r : ℕ) :
    u (j * K + r) ≤ q ^ j * β ^ (j * K + r) * u 0 := by
  have hr := pow_pos sys.beta_pos r
  calc
    u (j * K + r) ≤ β ^ r * u (j * K) := sys.step_grow (j * K) r
    _ ≤ β ^ r * (q ^ j * β ^ (j * K) * u 0) :=
      mul_le_mul_of_nonneg_left (sys.block_bound j) hr.le
    _ = q ^ j * β ^ (j * K + r) * u 0 := by
      rw [pow_add]; ring

/-- When `q < 1`, the unmatched mass `u k` is `o(β^k)`. This is the shared
asymptotic engine behind `UnmatchedDecay.unmatched_small`. -/
theorem scale_negligible {u : ℕ → ℝ} {β : ℝ} {K : ℕ} {q : ℝ}
    (sys : BlockedScaleSystem u β K q) (hq : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → u k ≤ ε * β ^ k := by
  have lim : Tendsto (fun j : ℕ => q ^ j * u 0) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one sys.q_nonneg hq).mul_const (u 0)
    rwa [zero_mul] at h
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨j * K, fun k hk => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = j * K + r := ⟨k - j * K, by omega⟩
  calc
    u (j * K + r) ≤ q ^ j * β ^ (j * K + r) * u 0 := sys.bound j r
    _ = (q ^ j * u 0) * β ^ (j * K + r) := by ring
    _ ≤ ε * β ^ (j * K + r) :=
      mul_le_mul_of_nonneg_right hj.le (pow_pos sys.beta_pos _).le

/-- When `β = 1` and `q ≤ exp (-m * T)` over physical block duration `a * K ≤ T`,
`u j` decays exponentially in physical time `a * j`. This is the shared engine
behind `PhysicalTimeDecay.blocked_decay`. -/
theorem physical_exp_decay {u : ℕ → ℝ} {K : ℕ} {q a T m : ℝ}
    (sys : BlockedScaleSystem u 1 K q) (ha : 0 < a) (hm : 0 < m)
    (physical : a * K ≤ T) (hq : q ≤ Real.exp (-m * T)) (j : ℕ) :
    u j ≤ u 0 * Real.exp (m * T - m * (a * j)) := by
  let k := j / K
  let r := j % K
  have hkr : k * K + r = j := by
    dsimp [k, r]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have high : j < K * (k + 1) := by
    dsimp [k]
    have h := Nat.mod_lt j sys.block_pos
    have e := Nat.mod_add_div j K
    rw [Nat.mul_succ]
    omega
  have htime : a * j ≤ T * ((k : ℝ) + 1) := by
    have hj : (j : ℝ) ≤ (K : ℝ) * (k + 1) := by exact_mod_cast high.le
    calc
      a * j ≤ a * ((K : ℝ) * (k + 1)) := mul_le_mul_of_nonneg_left hj ha.le
      _ = (a * (K : ℝ)) * (k + 1) := by ring
      _ ≤ T * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right physical (by positivity)
  have hpow : q ^ k ≤ Real.exp (-m * T * (k : ℝ)) := by
    calc
      q ^ k ≤ (Real.exp (-m * T)) ^ k := pow_le_pow_left₀ sys.q_nonneg hq k
      _ = Real.exp (-m * T * (k : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hmain := sys.bound k r
  rw [hkr, one_pow, mul_one] at hmain
  calc
    u j ≤ q ^ k * u 0 := hmain
    _ ≤ Real.exp (-m * T * (k : ℝ)) * u 0 := mul_le_mul_of_nonneg_right hpow (sys.nonneg 0)
    _ = u 0 * Real.exp (-m * T * (k : ℝ)) := mul_comm _ _
    _ ≤ u 0 * Real.exp (m * T - m * (a * j)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sys.nonneg 0)
      have h := mul_le_mul_of_nonneg_left htime hm.le
      linarith only [h]

/-- A blocked decay system at `β = 1`, `a = 1`, `q ≤ exp (-m * T)` excludes
spectral mass below `m`. -/
theorem spectral_interval_zero {u : ℕ → ℝ} {K : ℕ} {q T m r : ℝ}
    (sys : BlockedScaleSystem u 1 K q) (hm : 0 < m) (hr : r < m)
    (physical : (K : ℝ) ≤ T) (hq : q ≤ Real.exp (-m * T))
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hi : ∀ j : ℕ, Integrable (fun E : ℝ => Real.exp (-(j : ℝ) * E)) ν)
    (dom : ∀ j : ℕ, (∫ E, Real.exp (-(j : ℝ) * E) ∂ν) ≤ u j) :
    ν (Set.Iic r) = 0 := by
  refine PhysicalTimeDecay.spectral_interval_zero ν (C := u 0 * Real.exp (m * T)) hr hi fun j => ?_
  calc
    (∫ E, Real.exp (-(j : ℝ) * E) ∂ν) ≤ u j := dom j
    _ ≤ u 0 * Real.exp (m * T - m * ((1 : ℝ) * j)) :=
      sys.physical_exp_decay one_pos hm (by simpa using physical) hq j
    _ = (u 0 * Real.exp (m * T)) * Real.exp (-m * (j : ℝ)) := by
      rw [Real.exp_sub, one_mul, div_eq_mul_inv, ← Real.exp_neg]
      ring_nf

/-- Any antitone nonnegative sequence with a block contraction gives a
`BlockedScaleSystem` at `β = 1`. -/
theorem of_antitone {u : ℕ → ℝ} {K : ℕ} {q : ℝ}
    (h0 : ∀ k, 0 ≤ u k) (mono : Antitone u) (hK : 0 < K) (hq : 0 ≤ q)
    (step : ∀ j, u (j + K) ≤ q * u j) :
    BlockedScaleSystem u 1 K q where
  nonneg := h0
  beta_pos := one_pos
  block_pos := hK
  q_nonneg := hq
  step_grow k r := by
    rw [one_pow, one_mul]
    exact mono (Nat.le_add_right k r)
  block_drop j := by
    rw [one_pow, mul_one]
    exact step (j * K)

/-- Any nonnegative sequence at `β = 1` satisfying one-step contraction
`u (j + 1) ≤ q * u j` with `0 ≤ q ≤ 1` is a `BlockedScaleSystem` with `K = 1`. -/
theorem of_one_step {u : ℕ → ℝ} {q : ℝ}
    (h0 : ∀ k, 0 ≤ u k) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (step : ∀ j, u (j + 1) ≤ q * u j) :
    BlockedScaleSystem u 1 1 q where
  nonneg := h0
  beta_pos := one_pos
  block_pos := one_pos
  q_nonneg := hq0
  step_grow k r := by
    rw [one_pow, one_mul]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc]
      calc
        u (k + r + 1) ≤ q * u (k + r) := step (k + r)
        _ ≤ 1 * u (k + r) := mul_le_mul_of_nonneg_right hq1 (h0 _)
        _ = u (k + r) := one_mul _
        _ ≤ u k := ih
  block_drop j := by
    rw [mul_one, one_pow, mul_one]
    exact step j

end BlockedScaleSystem

end BlockedScale

section CollarCancellation

/-- Discrete telescoping collar identity: the bulk interior cancels, leaving
only the initial and terminal collars of width `d`. -/
theorem discrete_collar_identity (m : ℕ → ℝ) (d s N : ℕ) :
    (∑ j ∈ Finset.range N, (m (s + j) - m (s + j + d))) =
      (∑ i ∈ Finset.range d, m (s + i)) - ∑ i ∈ Finset.range d, m (s + N + i) := by
  have collar (j : ℕ) :
      ((∑ i ∈ Finset.range d, m (s + j + i)) -
        (∑ i ∈ Finset.range d, m (s + (j + 1) + i))) =
        m (s + j) - m (s + j + d) := by
    let a (i : ℕ) := m (s + j + i)
    have e (i : ℕ) : m (s + (j + 1) + i) = a (i + 1) := by
      dsimp [a]
      congr 1
      omega
    simp_rw [e]
    change (∑ i ∈ Finset.range d, a i) - (∑ i ∈ Finset.range d, a (i + 1)) = a 0 - a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih]
  simp_rw [← collar]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Discrete collar bound: independent of the strip length `N`. -/
theorem discrete_collar_bound (m : ℕ → ℝ) {M : ℝ}
    (hm : ∀ k, |m k| ≤ M) (d s N : ℕ) :
    |∑ j ∈ Finset.range N, (m (s + j) - m (s + j + d))| ≤ 2 * (d : ℝ) * M := by
  rw [discrete_collar_identity]
  have seg (k₀ : ℕ) : |∑ i ∈ Finset.range d, m (k₀ + i)| ≤ (d : ℝ) * M := by
    calc
      |∑ i ∈ Finset.range d, m (k₀ + i)| ≤ ∑ i ∈ Finset.range d, |m (k₀ + i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range d, M := Finset.sum_le_sum fun i _ => hm (k₀ + i)
      _ = (d : ℝ) * M := by simp
  calc
    |(∑ i ∈ Finset.range d, m (s + i)) - ∑ i ∈ Finset.range d, m (s + N + i)| ≤
        |∑ i ∈ Finset.range d, m (s + i)| + |∑ i ∈ Finset.range d, m (s + N + i)| :=
      abs_sub _ _
    _ ≤ (d : ℝ) * M + (d : ℝ) * M := add_le_add (seg s) (seg (s + N))
    _ = 2 * (d : ℝ) * M := by ring

/-- Asymptotic collar exclusion: a nonnegative pairing bounded by a fixed collar
constant over strips of arbitrarily large effective length `L - r₀` must vanish.
Used by Pisot `NoRealTrap.only_length`. -/
theorem collar_vanish_of_unbounded_length {α r₀ C : ℝ} (hα : 0 ≤ α)
    (unbounded : ∀ q : ℝ, ∃ L : ℝ, q ≤ L - r₀ ∧ α * (L - r₀) ≤ C) :
    α = 0 := by
  by_contra hne
  have hpos : 0 < α := lt_of_le_of_ne hα (Ne.symm hne)
  obtain ⟨L, hq, hbound⟩ := unbounded ((|C| + 1) / α)
  have hmul : α * ((|C| + 1) / α) ≤ α * (L - r₀) :=
    mul_le_mul_of_nonneg_left hq hα
  have heq : α * ((|C| + 1) / α) = |C| + 1 := by field_simp [hne]
  linarith [le_abs_self C]

/-- Strip-area collar contraction: a uniform linear bound on the strip covariance
area forces contraction once the physical duration `a * N` exceeds `C`. -/
theorem collar_area_contraction (V : ℕ → ℝ) (mono : Antitone V)
    {a C : ℝ} (ha : 0 < a) {N : ℕ} (hN : 0 < N)
    (area : a ^ 2 * (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      V (max (i - j) (j - i))) ≤ C * (a * N) * V 0) :
    V (N - 1) ≤ (C / (a * N)) * V 0 :=
  PhysicalTimeDecay.blocked_loss_from_strip_area V mono ha hN area

end CollarCancellation

section DualCarrier

/-- Faithful probes: any mode on which every probe vanishes is zero. -/
def FaithfulProbes {ι Mode : Type*} [Zero Mode] (probe : ι → Mode → ℝ) : Prop :=
  ∀ x : Mode, (∀ i : ι, probe i x = 0) → x = 0

/-- Asymptotic carrier exclusion from faithful collar-bounded probes:
every probe sees an arbitrarily long strip with fixed collar cap, forcing `x = 0`. -/
theorem faithful_vanish_of_collar {ι Mode : Type*} [Zero Mode]
    (probe : ι → Mode → ℝ) (faithful : FaithfulProbes probe) (x : Mode)
    (collar : ∀ i : ι, ∃ r₀ C : ℝ, ∀ q : ℝ, ∃ L : ℝ, q ≤ L - r₀ ∧ |probe i x| * (L - r₀) ≤ C) :
    x = 0 := by
  apply faithful x
  intro i
  obtain ⟨r₀, C, hC⟩ := collar i
  exact abs_eq_zero.mp (collar_vanish_of_unbounded_length (abs_nonneg _) hC)

/-- Hilbert-space block gap from either probe synthesis or strip-area collar
coercivity, chained directly into `BlockedScaleSystem` and `spectral_interval_zero`. -/
theorem hilbert_blocked_system_of_step_gap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : H →ₗ[ℝ] H) (contract : ∀ x, ‖P x‖ ≤ ‖x‖)
    {K : ℕ} (hK : 0 < K) {q : ℝ} (hq0 : 0 ≤ q)
    (step : ∀ x : H, ‖(P ^ K) x‖ ^ 2 ≤ q * ‖x‖ ^ 2) (x : H) :
    BlockedScaleSystem (fun j => ‖(P ^ j) x‖ ^ 2) 1 K q := by
  refine BlockedScaleSystem.of_antitone (fun _ => sq_nonneg _) ?_ hK hq0 ?_
  · refine antitone_nat_of_succ_le fun j => ?_
    have hstep : (P ^ (j + 1)) x = P ((P ^ j) x) := by
      rw [pow_succ', Module.End.mul_apply]
    rw [hstep]
    exact pow_le_pow_left₀ (norm_nonneg _) (contract _) 2
  · intro j
    have hadd : (P ^ (j + K)) x = (P ^ K) ((P ^ j) x) := by
      rw [add_comm, pow_add, Module.End.mul_apply]
    rw [hadd]
    exact step ((P ^ j) x)

/-- Probe-synthesis coercivity yields a `BlockedScaleSystem` with contraction
`1 - σ^2 / C`, exponential physical-time decay, and spectral-interval exclusion. -/
theorem blocked_system_of_probe_synthesis
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : H →ₗ[ℝ] H) (Q : H →ₗ[ℝ] E)
    (balance : ∀ x, ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 = ‖x‖ ^ 2)
    {K : ℕ} (hK : 0 < K) {C σ : ℝ} (hC : 0 < C) (hσ : 0 ≤ σ) (hle : σ ^ 2 ≤ C)
    (probes : ∀ x : H, ‖x‖ = 1 → ∃ e : ℕ → E,
      (∑ j ∈ Finset.range K, ‖e j‖ ^ 2) ≤ C ∧
        σ ≤ ∑ j ∈ Finset.range K, inner ℝ (e j) (Q ((P ^ j) x)))
    (x : H) :
    BlockedScaleSystem (fun j => ‖(P ^ j) x‖ ^ 2) 1 K (1 - σ ^ 2 / C) := by
  have hcontract : ∀ y : H, ‖P y‖ ≤ ‖y‖ := fun y => by
    have h := balance y
    have hq : 0 ≤ ‖Q y‖ ^ 2 := sq_nonneg _
    have hsq : ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith only [h, hq]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hq0 : 0 ≤ 1 - σ ^ 2 / C := by
    rw [sub_nonneg, div_le_one hC]
    exact hle
  refine hilbert_blocked_system_of_step_gap P hcontract hK hq0 (fun y => ?_) x
  by_cases hy : y = 0
  · subst hy; simp
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let y₁ := ‖y‖⁻¹ • y
  have hy₁ : ‖y₁‖ = 1 := by
    simp [y₁, norm_smul, inv_mul_cancel₀ hny]
  obtain ⟨e, hload, hsig⟩ := probes y₁ hy₁
  have hgap := PersistentCarrier.gap_from_probe_synthesis P Q balance y₁ hy₁ e K hC hσ hload hsig
  have hpow : (P ^ K) y₁ = ‖y‖⁻¹ • (P ^ K) y := by
    simp [y₁, map_smul]
  rw [hpow, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_pow, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hy))] at hgap
  simpa only [mul_comm (‖y‖ ^ 2) (1 - σ ^ 2 / C)] using hgap

end DualCarrier

end Foundations.Spectral.UnifiedCarrierGap
