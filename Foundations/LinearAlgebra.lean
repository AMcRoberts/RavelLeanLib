import Mathlib
import Foundations.WordSubstitution

/-!
# `Foundations.LinearAlgebra`

Small linear-algebra facts the `Sources/*` transcriptions cite that Mathlib
does not package directly.

* `fathi_degree_count_contradiction` — proven here in full.
* `perronFrobenius_stochastic_power_tendsto` — proven here in full via the
  Dobrushin ergodic coefficient (TV-contraction, submultiplicativity, and a
  strictly-positive-power common-mass estimate).
* `iterate_length_le_eigen_geometric` — proven here in full (LEFT Perron
  eigenvector, i.e. right eigenvector of the transposed incidence matrix, since
  `|σⁿ(a)|` is a column sum of `Mⁿ`).

The prose blocks that follow record the stage-1 proof sketches.
-/

namespace Foundations
namespace LinearAlgebra

open scoped BigOperators Matrix
open Filter Topology

/-!
## `perronFrobenius_stochastic_power_tendsto` — proof prose (stage 1)

Dobrushin ergodic-coefficient argument.  `P` is row-stochastic, entrywise
nonnegative, with a strictly positive stationary distribution `π`, and some
power `P ^ N` (`N > 0`) is entrywise strictly positive.  Goal: every entry
`(P ^ n) i j → π j`.

1. **Dobrushin coefficient.**  For a row-stochastic `Q : Matrix State State ℝ`
   put `δ Q := ⨆ (i i' : State), (1/2) * ∑ j, |Q i j - Q i' j|`
   (equivalently `⨆ i i', (1 - ∑ j, min (Q i j) (Q i' j))` using that both rows
   sum to `1`).  `0 ≤ δ Q ≤ 1`.

2. **Positivity gap.**  If `∀ i j, 0 < Q i j`, set `m := ⨅ (i j : State), Q i j`
   (`0 < m` by finiteness).  For any rows `i i'`,
   `∑ j, min (Q i j) (Q i' j) ≥ ∑ j, m = Fintype.card State * m`, hence
   `δ Q ≤ 1 - Fintype.card State * m`.  Since `∑ j, Q i j = 1` and there are
   `card State` entries each `≥ m`, `card State * m ≤ 1`; and `card State ≥ 1`
   (`State` is nonempty because `π` is a positive probability vector), `m > 0`,
   so `Fintype.card State * m > 0` when `card State ≥ 2`; when `card State = 1`
   every row is `(1)` and `δ Q = 0`.  Either way `δ Q < 1`.

3. **Contraction on zero-sum vectors.**  For row-stochastic `Q` and vectors
   `u v : State → ℝ` with `∑ a, u a = ∑ a, v a`, writing `w := u - v`
   (`∑ w = 0`), `‖Q.vecMul w‖₁ = ∑ j, |∑ i, w i * Q i j| ≤ δ Q * ∑ i, |w i|
   = δ Q * ‖w‖₁`.  (Standard: split `w` into positive and negative parts of
   equal total mass `t`, `Q.vecMul w = t (Q.vecMul p⁺ - Q.vecMul p⁻)` with
   `p⁺, p⁻` probability vectors, and `‖Q.vecMul p⁺ - Q.vecMul p⁻‖₁ ≤ 2 δ Q`.)

4. **Submultiplicativity.**  `δ (Q₁ * Q₂) ≤ δ Q₁ * δ Q₂` for row-stochastic
   `Q₁ Q₂`: apply step 3 with `Q := Q₂` to the rows `u := (Q₁) i`,
   `v := (Q₁) i'` (each a probability vector, equal sums `1`), giving
   `∑ j |(Q₁*Q₂) i j - (Q₁*Q₂) i' j| ≤ δ Q₂ * ∑ k |Q₁ i k - Q₁ i' k|
   ≤ δ Q₂ * (2 δ Q₁)`; take `⨆` and halve.

5. **Geometric decay.**  `c := δ (P ^ N) < 1` by steps 1–2 and `hprim`.
   `P ^ n` is row-stochastic for every `n` (product of row-stochastic
   matrices).  By step 4 and induction `δ (P ^ (k * N)) ≤ c ^ k → 0`, and
   `δ (P ^ n)` is nonincreasing in `n` (step 4 with one factor `P`), so
   `δ (P ^ n) → 0`.

6. **Cauchy ⇒ limit.**  Fix `i`.  For `m ≥ n`, row `i` of `P ^ m` is
   `(row i of P ^ n) * P ^ (m - n)`, and by step 3
   `‖(P ^ m) i - (P ^ n) i‖₁ ≤ δ (P ^ n) * 2 → 0`, so `(fun n => (P ^ n) i)`
   is `‖·‖₁`-Cauchy in the finite-dimensional space `State → ℝ`; it converges
   to some probability vector `ρ i`.  Applying `P` and continuity,
   `ρ i = ρ i * P` is stationary; from step 2 the stationary probability
   vector is unique, and `π` is one (`hstat`, `hπ`, `hprob`), so `ρ i = π`.
   Entrywise `(P ^ n) i j → π j`.

Mathlib hooks: `Matrix.mul_apply`, `Matrix.pow_succ`, `Finset.sum_...`,
`abs_sum_le_sum_abs`, `cauchySeq_of_le_geometric` / `CauchySeq.tendsto_limUnder`
in `pi`/`EuclideanSpace`, `tendsto_pow_atTop_nhds_zero_of_lt_one`,
`tendsto_nhds_unique`.
-/
noncomputable def dobrushin {S : Type*} [Fintype S] [Nonempty S] (Q : Matrix S S ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × S =>
    (1 / 2 : ℝ) * ∑ j, |Q p.1 j - Q p.2 j|)

private lemma dobrushin_nonneg
    {S : Type*} [Fintype S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j) :
    0 ≤ dobrushin Q := by
  unfold dobrushin
  let p : S × S := (Classical.choice ‹Nonempty S›, Classical.choice ‹Nonempty S›)
  have hp := Finset.le_sup'
    (fun p : S × S => (1 / 2 : ℝ) * ∑ j, |Q p.1 j - Q p.2 j|)
    (Finset.mem_univ p)
  have hterm : 0 ≤ (1 / 2 : ℝ) * ∑ j, |Q p.1 j - Q p.2 j| := by positivity
  linarith

private lemma pow_row_stochastic
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (hstoch : ∀ i, ∑ j, P i j = 1) :
    ∀ n i, ∑ j, (P ^ n) i j = 1 := by
  intro n
  induction n with
  | zero => intro i; simp [Matrix.one_apply]
  | succ n ih =>
      intro i
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hstoch, mul_one]
      exact ih i

private lemma dobrushin_lt_one_of_pos
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (hstoch : ∀ i, ∑ j, Q i j = 1)
    (hpos : ∀ i j, 0 < Q i j) :
    dobrushin Q < 1 := by
  set m := Finset.univ.inf' Finset.univ_nonempty
      (fun p : S × S => Q p.1 p.2) with hm
  have hmpos : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]
    rintro ⟨i, j⟩ -
    exact hpos i j
  have hkey : ∀ p : S × S,
      (1 / 2 : ℝ) * ∑ j, |Q p.1 j - Q p.2 j| ≤
        1 - Fintype.card S * m := by
    rintro ⟨i, i'⟩
    have habs : ∀ j, |Q i j - Q i' j| =
        Q i j + Q i' j - 2 * min (Q i j) (Q i' j) := by
      intro j
      rcases le_total (Q i j) (Q i' j) with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left h]
        ring
      · rw [abs_of_nonneg (by linarith), min_eq_right h]
        ring
    have hsum : ∑ j, |Q i j - Q i' j| =
        2 - 2 * ∑ j, min (Q i j) (Q i' j) := by
      simp_rw [habs]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hstoch i,
        hstoch i', ← Finset.mul_sum]
      ring
    have hmin_lb : (Fintype.card S : ℝ) * m ≤
        ∑ j, min (Q i j) (Q i' j) := by
      calc
        (Fintype.card S : ℝ) * m = ∑ _ : S, m := by simp
        _ ≤ ∑ j, min (Q i j) (Q i' j) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          exact le_min (Finset.inf'_le _ (Finset.mem_univ (i, j)))
            (Finset.inf'_le _ (Finset.mem_univ (i', j)))
    rw [hsum]
    nlinarith [hmin_lb]
  have hle : dobrushin Q ≤ 1 - Fintype.card S * m := by
    unfold dobrushin
    exact Finset.sup'_le _ _ (fun p _ => hkey p)
  have hcm : 0 < (Fintype.card S : ℝ) * m :=
    mul_pos (by exact_mod_cast Fintype.card_pos) hmpos
  linarith

private lemma convexComb_contract
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (p q : S → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hpsum : ∑ i, p i = 1) (hqsum : ∑ i, q i = 1) :
    ∑ j, |∑ i, (p i - q i) * Q i j| ≤ 2 * dobrushin Q := by
  let wplus : S → ℝ := fun i => max (p i - q i) 0
  let wminus : S → ℝ := fun i => max (-(p i - q i)) 0
  have hdecomp : ∀ i, p i - q i = wplus i - wminus i := by
    intro i
    dsimp [wplus, wminus]
    rcases le_total (p i - q i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hsplit : ∀ i, |p i - q i| =
      max (p i - q i) 0 + max (q i - p i) 0 := by
    intro i
    rcases le_total (p i) (q i) with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
  have hzero : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hpsum, hqsum]
    ring
  have hequal : ∑ i, wplus i = ∑ i, wminus i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← hdecomp]
    exact hzero
  have habs : ∀ i, |p i - q i| = wplus i + wminus i := by
    intro i
    dsimp [wplus, wminus]
    simpa [sub_eq_add_neg, add_comm] using hsplit i
  have hmass : ∑ i, |p i - q i| =
      ∑ i, wplus i + ∑ i, wminus i := by
    simp_rw [habs]
    rw [Finset.sum_add_distrib]
  -- Insert `∑ q = 1` and `∑ p = 1` to bilinearise, then triangle-inequality
  -- down to `∑ i ∑ k p i q k (∑ j |Q i j - Q k j|) ≤ ∑ i ∑ k p i q k (2 δ)`.
  clear hdecomp hsplit hzero hequal habs hmass wplus wminus
  have hid : ∀ j, (∑ i, (p i - q i) * Q i j)
      = ∑ i, ∑ k, p i * q k * (Q i j - Q k j) := by
    intro j
    have hA : ∑ i, ∑ k, p i * q k * Q i j = ∑ i, p i * Q i j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hrw : ∀ k, p i * q k * Q i j = (p i * Q i j) * q k := fun k => by ring
      simp_rw [hrw, ← Finset.mul_sum, hqsum, mul_one]
    have hB : ∑ i, ∑ k, p i * q k * Q k j = ∑ i, q i * Q i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hrw : ∀ i, p i * q k * Q k j = (q k * Q k j) * p i := fun i => by ring
      simp_rw [hrw, ← Finset.mul_sum, hpsum, mul_one]
    have hexpand : ∑ i, ∑ k, p i * q k * (Q i j - Q k j)
        = (∑ i, ∑ k, p i * q k * Q i j) - ∑ i, ∑ k, p i * q k * Q k j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hexpand, hA, hB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hrowbnd : ∀ i k : S, ∑ j, |Q i j - Q k j| ≤ 2 * dobrushin Q := by
    intro i k
    have hle := Finset.le_sup' (s := (Finset.univ : Finset (S × S)))
      (f := fun r : S × S => (1 / 2 : ℝ) * ∑ j, |Q r.1 j - Q r.2 j|)
      (Finset.mem_univ (i, k))
    simp only at hle
    have : (1 / 2 : ℝ) * ∑ j, |Q i j - Q k j| ≤ dobrushin Q := hle
    linarith
  calc
    ∑ j, |∑ i, (p i - q i) * Q i j|
        = ∑ j, |∑ i, ∑ k, p i * q k * (Q i j - Q k j)| := by
          exact Finset.sum_congr rfl (fun j _ => by rw [hid j])
    _ ≤ ∑ j, ∑ i, ∑ k, p i * q k * |Q i j - Q k j| := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum (fun k _ => ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hp i), abs_of_nonneg (hq k)]
    _ = ∑ i, ∑ k, p i * q k * ∑ j, |Q i j - Q k j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
    _ ≤ ∑ i, ∑ k, p i * q k * (2 * dobrushin Q) := by
          refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => ?_))
          exact mul_le_mul_of_nonneg_left (hrowbnd i k)
            (mul_nonneg (hp i) (hq k))
    _ = 2 * dobrushin Q := by
          have hk : ∀ i, ∑ k, p i * q k * (2 * dobrushin Q)
              = p i * (2 * dobrushin Q) := by
            intro i
            have hrw : ∀ k, p i * q k * (2 * dobrushin Q)
                = (p i * (2 * dobrushin Q)) * q k := fun k => by ring
            simp_rw [hrw, ← Finset.mul_sum, hqsum, mul_one]
          simp_rw [hk, ← Finset.sum_mul, hpsum, one_mul]

private lemma dobrushin_le_one
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j) (hs : ∀ i, ∑ j, Q i j = 1) :
    dobrushin Q ≤ 1 := by
  unfold dobrushin
  refine Finset.sup'_le _ _ (fun r _ => ?_)
  obtain ⟨i, i'⟩ := r
  have hb : ∑ j, |Q i j - Q i' j| ≤ ∑ j, (Q i j + Q i' j) := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    calc |Q i j - Q i' j| ≤ |Q i j| + |Q i' j| := abs_sub _ _
      _ = Q i j + Q i' j := by
        rw [abs_of_nonneg (hQ i j), abs_of_nonneg (hQ i' j)]
  rw [Finset.sum_add_distrib, hs i, hs i'] at hb
  simp only
  linarith

private lemma dobrushin_contract
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q : Matrix S S ℝ) (hQ : ∀ i j, 0 ≤ Q i j)
    (u v : S → ℝ) (huv : ∑ i, u i = ∑ i, v i) :
    ∑ j, |∑ i, (u i - v i) * Q i j| ≤ dobrushin Q * ∑ i, |u i - v i| := by
  set w := fun i => u i - v i with hw
  set wp := fun i => max (w i) 0 with hwp
  set wm := fun i => max (-(w i)) 0 with hwm
  have hwd : ∀ i, w i = wp i - wm i := by
    intro i; simp only [hwp, hwm]
    rcases le_total (w i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have habs : ∀ i, |w i| = wp i + wm i := by
    intro i; simp only [hwp, hwm]
    rcases le_total (w i) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  have hwzero : ∑ i, w i = 0 := by
    simp only [hw]; rw [Finset.sum_sub_distrib, huv]; ring
  have hpm : ∑ i, wp i = ∑ i, wm i := by
    have h0 : ∑ i, (wp i - wm i) = 0 := by simp_rw [← hwd]; exact hwzero
    rwa [Finset.sum_sub_distrib, sub_eq_zero] at h0
  set t := ∑ i, wp i with ht
  have htnn : 0 ≤ t := Finset.sum_nonneg (fun i _ => le_max_right _ _)
  have ht2 : ∑ i, |w i| = 2 * t := by
    simp_rw [habs]; rw [Finset.sum_add_distrib, ← hpm]; ring
  rcases htnn.eq_or_lt with h0 | h0
  · have hwp0 : ∀ i, wp i = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => le_max_right _ _)).1 h0.symm i (Finset.mem_univ i)
    have hwm0 : ∀ i, wm i = 0 := by
      have hsm : ∑ i, wm i = 0 := hpm.symm.trans h0.symm
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => le_max_right _ _)).1 hsm i (Finset.mem_univ i)
    have hw0 : ∀ i, w i = 0 := fun i => by rw [hwd i, hwp0, hwm0]; ring
    have hz : ∀ j, ∑ i, (u i - v i) * Q i j = 0 := by
      intro j
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi : u i - v i = w i := rfl
      rw [hi, hw0 i, zero_mul]
    simp_rw [hz]
    simp only [abs_zero, Finset.sum_const_zero]
    exact mul_nonneg (dobrushin_nonneg Q hQ) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  · have htne : t ≠ 0 := h0.ne'
    set p := fun i => wp i / t with hp
    set q := fun i => wm i / t with hq
    have hpnn : ∀ i, 0 ≤ p i := fun i => div_nonneg (le_max_right _ _) h0.le
    have hqnn : ∀ i, 0 ≤ q i := fun i => div_nonneg (le_max_right _ _) h0.le
    have hps : ∑ i, p i = 1 := by
      have : ∑ i, p i = (∑ i, wp i) / t := by
        simp only [hp]; rw [Finset.sum_div]
      rw [this, ← ht, div_self htne]
    have hqs : ∑ i, q i = 1 := by
      have : ∑ i, q i = (∑ i, wm i) / t := by
        simp only [hq]; rw [Finset.sum_div]
      rw [this, ← hpm, div_self htne]
    have hcc := convexComb_contract Q hQ p q hpnn hqnn hps hqs
    have hscale : ∀ j, ∑ i, (u i - v i) * Q i j =
        t * ∑ i, (p i - q i) * Q i j := by
      intro j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : u i - v i = w i := rfl
      simp only [hp, hq]
      rw [hi, hwd i]
      field_simp
    calc
      ∑ j, |∑ i, (u i - v i) * Q i j| =
          t * ∑ j, |∑ i, (p i - q i) * Q i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hscale j, abs_mul, abs_of_nonneg h0.le]
      _ ≤ t * (2 * dobrushin Q) := mul_le_mul_of_nonneg_left hcc h0.le
      _ = dobrushin Q * ∑ i, |u i - v i| := by rw [ht2]; ring

private lemma dobrushin_mul_le
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (Q₁ Q₂ : Matrix S S ℝ) (hQ₁ : ∀ i j, 0 ≤ Q₁ i j) (hQ₂ : ∀ i j, 0 ≤ Q₂ i j)
    (hs₁ : ∀ i, ∑ j, Q₁ i j = 1) :
    dobrushin (Q₁ * Q₂) ≤ dobrushin Q₁ * dobrushin Q₂ := by
  unfold dobrushin
  refine Finset.sup'_le _ _ (fun r _ => ?_)
  obtain ⟨i, i'⟩ := r
  have hentry : ∀ j, (Q₁ * Q₂) i j - (Q₁ * Q₂) i' j =
      ∑ k, (Q₁ i k - Q₁ i' k) * Q₂ k j := by
    intro j
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hcontr := dobrushin_contract Q₂ hQ₂ (Q₁ i) (Q₁ i') (by rw [hs₁, hs₁])
  have hrow : ∑ k, |Q₁ i k - Q₁ i' k| ≤ 2 * dobrushin Q₁ := by
    have hle := Finset.le_sup' (s := (Finset.univ : Finset (S × S)))
      (f := fun r : S × S => (1 / 2 : ℝ) * ∑ j, |Q₁ r.1 j - Q₁ r.2 j|)
      (Finset.mem_univ (i, i'))
    simp only at hle
    have h := (show (1 / 2 : ℝ) * ∑ k, |Q₁ i k - Q₁ i' k| ≤ dobrushin Q₁ from hle)
    linarith
  have hδ₂ : 0 ≤ dobrushin Q₂ := dobrushin_nonneg Q₂ hQ₂
  calc
    (1 / 2 : ℝ) * ∑ j, |(Q₁ * Q₂) i j - (Q₁ * Q₂) i' j| =
        (1 / 2) * ∑ j, |∑ k, (Q₁ i k - Q₁ i' k) * Q₂ k j| := by
      exact congrArg _ (Finset.sum_congr rfl (fun j _ => by rw [hentry j]))
    _ ≤ (1 / 2) * (dobrushin Q₂ * ∑ k, |Q₁ i k - Q₁ i' k|) :=
      mul_le_mul_of_nonneg_left hcontr (by norm_num)
    _ ≤ (1 / 2) * (dobrushin Q₂ * (2 * dobrushin Q₁)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left hrow hδ₂
    _ = dobrushin Q₁ * dobrushin Q₂ := by ring

theorem perronFrobenius_stochastic_power_tendsto
    {State : Type*} [Fintype State] [DecidableEq State]
    (P : Matrix State State ℝ) (π : State → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hstoch : ∀ i, ∑ j, P i j = 1)
    (hπ : ∀ i, 0 < π i) (hprob : ∑ i, π i = 1)
    (hstat : ∀ j, ∑ i, π i * P i j = π j)
    (hprim : ∃ N : ℕ, 0 < N ∧ ∀ i j, 0 < (P ^ N) i j) :
    ∀ (i j : State), Tendsto (fun n : ℕ => (P ^ n) i j) atTop (nhds (π j)) := by
  haveI : Nonempty State := by
    rcases isEmpty_or_nonempty State with h | h
    · exact absurd hprob (by simp [Finset.univ_eq_empty])
    · exact h
  -- powers of `P` are entrywise nonnegative and row-stochastic
  have hPn_nonneg : ∀ n a b, 0 ≤ (P ^ n) a b := by
    intro n
    induction n with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
        intro a b
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih a k) (hP k b))
  have hPn_stoch : ∀ n a, ∑ b, (P ^ n) a b = 1 := pow_row_stochastic P hstoch
  obtain ⟨N, _hNpos, hNstrict⟩ := hprim
  set c := dobrushin (P ^ N) with hc
  have hc0 : 0 ≤ c := dobrushin_nonneg _ (hPn_nonneg N)
  have hc1 : c < 1 :=
    dobrushin_lt_one_of_pos (P ^ N) (hPn_nonneg N) (hPn_stoch N) hNstrict
  -- `dobrushin (P ^ ·)` is antitone
  have hanti : ∀ a b, dobrushin (P ^ (a + b)) ≤ dobrushin (P ^ a) := by
    intro a b
    rw [pow_add]
    calc dobrushin (P ^ a * P ^ b)
        ≤ dobrushin (P ^ a) * dobrushin (P ^ b) :=
          dobrushin_mul_le _ _ (hPn_nonneg a) (hPn_nonneg b) (hPn_stoch a)
      _ ≤ dobrushin (P ^ a) * 1 :=
          mul_le_mul_of_nonneg_left
            (dobrushin_le_one _ (hPn_nonneg b) (hPn_stoch b))
            (dobrushin_nonneg _ (hPn_nonneg a))
      _ = dobrushin (P ^ a) := mul_one _
  have hantitone : Antitone (fun n => dobrushin (P ^ n)) := by
    intro m n hmn
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact hanti m b
  -- geometric decay on multiples of `N`
  have hgeom : ∀ k, dobrushin (P ^ (N * (k + 1))) ≤ c ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa [hc] using le_of_eq (by rw [Nat.mul_one])
    | succ k ih =>
        have hsplit : N * (k + 1 + 1) = N * (k + 1) + N := by ring
        rw [hsplit, pow_add]
        calc dobrushin (P ^ (N * (k + 1)) * P ^ N)
            ≤ dobrushin (P ^ (N * (k + 1))) * dobrushin (P ^ N) :=
              dobrushin_mul_le _ _ (hPn_nonneg _) (hPn_nonneg _) (hPn_stoch _)
          _ ≤ c ^ (k + 1) * c :=
              mul_le_mul ih le_rfl hc0 (pow_nonneg hc0 _)
          _ = c ^ (k + 1 + 1) := by ring
  -- hence `dobrushin (P ^ n) → 0`
  have hd0 : Tendsto (fun n => dobrushin (P ^ n)) atTop (nhds 0) := by
    have hbdd : BddBelow (Set.range (fun n => dobrushin (P ^ n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dobrushin_nonneg _ (hPn_nonneg n)⟩
    have hto := tendsto_atTop_ciInf hantitone hbdd
    have hinf0 : (⨅ n, dobrushin (P ^ n)) = 0 := by
      refine le_antisymm ?_
        (le_ciInf (fun n => dobrushin_nonneg _ (hPn_nonneg n)))
      have hcpow : Tendsto (fun k => c ^ (k + 1)) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (tendsto_add_atTop_nat 1)
      have hle : ∀ k, (⨅ n, dobrushin (P ^ n)) ≤ c ^ (k + 1) := fun k =>
        le_trans (ciInf_le hbdd (N * (k + 1))) (hgeom k)
      exact ge_of_tendsto hcpow (Filter.Eventually.of_forall hle)
    rwa [hinf0] at hto
  -- `π` iterated through any `P ^ n`
  have hπiter : ∀ n j, ∑ a, π a * (P ^ n) a j = π j := by
    intro n
    induction n with
    | zero =>
        intro j
        simp only [pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq' Finset.univ j (fun _ => (π _ : ℝ))]
        simp
    | succ n ih =>
        intro j
        have : ∀ a, π a * (P ^ (n + 1)) a j
            = ∑ k, (π a * (P ^ n) a k) * P k j := by
          intro a
          rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        simp_rw [this]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, ih]
        exact hstat j
  -- every row of `P ^ n` is within `2 · dobrushin (P ^ n)` (ℓ¹) of `π`
  have hbound : ∀ n a j, |π j - (P ^ n) a j| ≤ 2 * dobrushin (P ^ n) := by
    intro n a j
    have hrep : π j - (P ^ n) a j
        = ∑ k, π k * ((P ^ n) k j - (P ^ n) a j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hπiter, ← Finset.sum_mul, hprob,
        one_mul]
    rw [hrep]
    have hrowpair : ∀ k, |(P ^ n) k j - (P ^ n) a j| ≤ 2 * dobrushin (P ^ n) := by
      intro k
      calc |(P ^ n) k j - (P ^ n) a j|
          ≤ ∑ j', |(P ^ n) k j' - (P ^ n) a j'| :=
            Finset.single_le_sum
              (f := fun j' => |(P ^ n) k j' - (P ^ n) a j'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        _ ≤ 2 * dobrushin (P ^ n) := by
            have hle := Finset.le_sup'
              (s := (Finset.univ : Finset (State × State)))
              (f := fun r : State × State =>
                (1 / 2 : ℝ) * ∑ j', |(P ^ n) r.1 j' - (P ^ n) r.2 j'|)
              (Finset.mem_univ (k, a))
            simp only at hle
            have : (1 / 2 : ℝ) * ∑ j', |(P ^ n) k j' - (P ^ n) a j'|
                ≤ dobrushin (P ^ n) := hle
            linarith
    calc |∑ k, π k * ((P ^ n) k j - (P ^ n) a j)|
        ≤ ∑ k, |π k * ((P ^ n) k j - (P ^ n) a j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, π k * |(P ^ n) k j - (P ^ n) a j| := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (hπ k).le]
      _ ≤ ∑ k, π k * (2 * dobrushin (P ^ n)) := by
          exact Finset.sum_le_sum
            (fun k _ => mul_le_mul_of_nonneg_left (hrowpair k) (hπ k).le)
      _ = 2 * dobrushin (P ^ n) := by
          rw [← Finset.sum_mul, hprob, one_mul]
  -- conclude
  intro i j
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (by simpa using hd0.const_mul 2)
  rw [Real.dist_eq, abs_sub_comm]
  exact hbound n i j

theorem fathi_degree_count_contradiction
    (g : ℕ) {p q c : Polynomial ℚ}
    (hp_monic : p.Monic) (hq_monic : q.Monic)
    (hp_irred : Irreducible p) (hq_irred : Irreducible q)
    (hp_deg : p.natDegree = g) (hq_deg : q.natDegree = g)
    (hp_div : p ∣ c) (hq_div : q ∣ c)
    (g' : ℕ) (hg' : g' < g) (hc_deg : c.natDegree = 2 * g') (hc_ne : c ≠ 0)
    (hpq : p ≠ q) : False := by
  have hcop : IsCoprime p q := by
    rcases EuclideanDomain.dvd_or_coprime p q hp_irred with h | h
    · exfalso
      apply hpq
      have hdeg : q.natDegree ≤ p.natDegree := by omega
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        hp_monic hq_monic h hdeg).symm
    · exact h
  have hprod : p * q ∣ c := hcop.mul_dvd hp_div hq_div
  have hle : (p * q).natDegree ≤ c.natDegree :=
    Polynomial.natDegree_le_of_dvd hprod hc_ne
  rw [Polynomial.natDegree_mul hp_monic.ne_zero hq_monic.ne_zero,
    hp_deg, hq_deg, hc_deg] at hle
  omega

/-!
## `iterate_length_le_eigen_geometric` — proof prose (stage 1)

`M := incidenceMatrix σ`, `M a b = (σ b).count a`, so the column sum
`∑ a, M a b = |σ b|` and `∑ a, (M ^ n) a b = |σⁿ(b)|`
(`= (substituteIterate σ n b).length`).  Column sums are the action of `Mᵀ`
on the all-ones vector, so the governing eigenvector is the LEFT Perron
eigenvector of `M`, i.e. a right eigenvector `y` of `Mᵀ` (real-cast):
`heig : (M.map (Nat.cast))ᵀ.mulVec y = α • y`, with `y > 0` and `α > 1`.
Write `Y⁺ := ⨆ a, y a`, `Y⁻ := ⨅ a, y a` (`0 < Y⁻ ≤ Y⁺`).

1. **Per-iterate bound.**  `((Mᵀ) ^ n).mulVec y = α ^ n • y` from `heig` by
   induction (`Matrix.mulVec` is linear and `(Mᵀ)^n` iterates it).  For each
   `b`,
   `Y⁻ * |σⁿ(b)| = Y⁻ * ∑ a, (M ^ n) a b
                 ≤ ∑ a, (M ^ n) a b * y a               -- entries ≥ 0, y a ≥ Y⁻
                 = ((Mᵀ) ^ n).mulVec y b = α ^ n * y b
                 ≤ α ^ n * Y⁺`,
   hence `((substituteIterate σ n b).length : ℝ) ≤ (Y⁺ / Y⁻) * α ^ n`
   (divide by `Y⁻ > 0`).  Here `((M ^ n) a b : ℝ) = ((M.map Nat.cast) ^ n) a b`
   via `Matrix.map_pow`, and `∑ a, (M ^ n) a b = |σⁿ(b)|` via
   `Foundations.WordSubstitution.parikh_substituteWord_fintypeSum` /
   `incidence_column_eq_parikh` iterated.

2. **Take the max over letters.**  `sup` is a finite max, so
   `((Finset.univ.sup fun a => (substituteIterate σ n a).length : ℕ) : ℝ)
     ≤ (Y⁺ / Y⁻) * α ^ n` from step 1 (`Finset.sup_le`, `Nat.cast_le`,
   `Nat.cast_sup` / monotone cast).

3. **Sum the geometric series.**  `∑ i ∈ Finset.range p, α ^ i
   = (α ^ p - 1) / (α - 1)` by `geom_sum_eq` (`α ≠ 1` from `hα`).  Therefore
   `∑ i ∈ Finset.range p, (sMaxLen σ i : ℝ)
     ≤ ∑ i ∈ Finset.range p, (Y⁺ / Y⁻) * α ^ i
     = (Y⁺ / Y⁻) * (α ^ p - 1) / (α - 1)`
   by `Finset.sum_le_sum`, `Finset.mul_sum`, and rearranging (`α - 1 > 0`).

Mathlib hooks: `Matrix.mulVec_smul`, `Matrix.map_pow`, `Matrix.transpose_pow`,
`Finset.sum_mul`, `Finset.mul_sum`, `Finset.sum_le_sum`, `Finset.sup_le`,
`geom_sum_eq`, `Nat.cast_sum`, `div_le_div_of_nonneg_right`.
-/
theorem iterate_length_le_eigen_geometric
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (σ : WordSubstitution.Substitution A) (α : ℝ) (y : A → ℝ)
    (heig : ((WordSubstitution.incidenceMatrix σ).map (fun n : ℕ => (n : ℝ)))ᵀ.mulVec y
      = α • y)
    (hy : ∀ a, 0 < y a) (hα : 1 < α) (p : ℕ) :
    (∑ i ∈ Finset.range p,
        ((Finset.univ.sup fun a => (WordSubstitution.substituteIterate σ i a).length : ℕ) : ℝ))
      ≤ (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * (α ^ p - 1) / (α - 1) := by
  /- have hlen : ∀ (w : List A), w.length = ∑ a, WordSubstitution.parikh w a := by
    intro w
    induction w with
    | nil => simp [WordSubstitution.parikh]
    | cons a w ih =>
        simp only [List.length_cons, WordSubstitution.parikh, List.count_cons,
          Finset.sum_add_distrib, ih]
        simp
  have hpow : ∀ (n : ℕ) (b : A),
      ((WordSubstitution.incidenceMatrix σ).map (fun k : ℕ => (k : ℝ)) ^ n).mulVec
          (Pi.single b 1) =
        (fun a => (WordSubstitution.parikh
          (WordSubstitution.substituteIterate σ n b) a : ℝ)) := by
    intro n b
    induction n with
    | zero =>
        funext a
        simp [WordSubstitution.parikh, WordSubstitution.incidenceMatrix,
          Pi.single_apply]
    | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        funext a
        simp only [Matrix.mulVec, Matrix.map_apply]
        rw [WordSubstitution.substituteIterate_succ,
          WordSubstitution.parikh_substituteWord_fintypeSum]
        simp [WordSubstitution.incidenceMatrix, mul_comm]
  have hymin : 0 < Finset.univ.inf' Finset.univ_nonempty y := by
    exact (Finset.lt_inf'_iff Finset.univ_nonempty).2
      (fun a _ => hy a)
  have hmax : ∀ (n : ℕ) (b : A),
      ((WordSubstitution.substituteIterate σ n b).length : ℝ) ≤
        (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ n := by
    intro n b
    let M : Matrix A A ℝ :=
      (WordSubstitution.incidenceMatrix σ).map (fun k : ℕ => (k : ℝ))
    have he : (M.transpose ^ n).mulVec y = α ^ n • y := by
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
          simp [heig, M, smul_eq_mul]
    have hb := congrFun he b
    have hweighted :
        ((WordSubstitution.substituteIterate σ n b).length : ℝ) *
            (Finset.univ.inf' Finset.univ_nonempty y) ≤ α ^ n * y b := by
      rw [← hlen (WordSubstitution.substituteIterate σ n b)]
      push_cast
      rw [← hpow n b]
      rw [← Matrix.transpose_pow]
      simp only [Matrix.mulVec, Matrix.transpose_apply]
      apply Finset.sum_le_sum
      intro a ha
      gcongr
      · positivity
      · exact Finset.inf'_le _ _ (Finset.mem_univ a)
    have hyb : y b ≤ Finset.univ.sup' Finset.univ_nonempty y :=
      Finset.le_sup' y (Finset.mem_univ b)
    have hαn : 0 ≤ α ^ n := by positivity
    have hdiv := (le_div_iff₀ hymin).mpr hweighted
    calc
      ((WordSubstitution.substituteIterate σ n b).length : ℝ) ≤
          (α ^ n * y b) / Finset.univ.inf' Finset.univ_nonempty y := hdiv
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ n := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        nlinarith
  have hsum : ∀ i ∈ Finset.range p,
      ((Finset.univ.sup fun a =>
          (WordSubstitution.substituteIterate σ i a).length : ℕ) : ℝ) ≤
        (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ i := by
    intro i hi
    have hle : ∀ a ∈ (Finset.univ : Finset A),
        (WordSubstitution.substituteIterate σ i a).length ≤
          Finset.univ.sup (fun a =>
            (WordSubstitution.substituteIterate σ i a).length) := by
      intro a ha
      exact Finset.le_sup (Finset.mem_univ a)
    have := Finset.sup_le (s := (Finset.univ : Finset A))
      (fun a ha => hmax i a)
    exact le_trans (by exact_mod_cast this) (hmax i (Classical.choice ‹Nonempty A›))
  calc
    ∑ i ∈ Finset.range p,
        ((Finset.univ.sup fun a =>
          (WordSubstitution.substituteIterate σ i a).length : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range p,
        (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ i :=
      Finset.sum_le_sum (fun i hi => hsum i hi)
    _ = (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) *
          (α ^ p - 1) / (α - 1) := by
      rw [← Finset.mul_sum, geom_sum_eq (by linarith [hα])]
  -/
  have hlen : ∀ (w : List A), w.length = ∑ a, WordSubstitution.parikh w a := by
    intro w
    induction w with
    | nil => simp [WordSubstitution.parikh]
    | cons c w ih =>
        simp only [List.length_cons, WordSubstitution.parikh, List.count_cons]
        rw [ih, Finset.sum_add_distrib]
        have hs : (∑ x, (if c = x then (1 : ℕ) else 0)) = 1 := by
          exact Fintype.sum_ite_eq c (fun _ : A => (1 : ℕ))
        simp only [beq_iff_eq] at *
        rw [hs]
        change (∑ a, List.count a w) + 1 = _
        rfl
  have hparikh : ∀ (n : ℕ) (b a : A),
      WordSubstitution.parikh (WordSubstitution.substituteIterate σ n b) a =
        (WordSubstitution.incidenceMatrix σ ^ n) a b := by
    intro n
    induction n with
    | zero =>
        intro b a
        simp only [WordSubstitution.substituteIterate_zero, pow_zero]
        simp only [WordSubstitution.parikh, Matrix.one_apply]
        by_cases h : a = b
        · subst b
          simp [WordSubstitution.parikh]
        · simp only [List.count_cons, List.count_nil, beq_iff_eq]
          by_cases h' : b = a <;> simp [h', h]
    | succ n ih =>
        intro b a
        rw [WordSubstitution.substituteIterate_succ,
          WordSubstitution.parikh_substituteWord_fintypeSum, pow_succ']
        simp only [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro k hk
        rw [ih]
  have hcol : ∀ (n : ℕ) (b : A),
      (WordSubstitution.substituteIterate σ n b).length =
        ∑ a, (WordSubstitution.incidenceMatrix σ ^ n) a b := by
    intro n b
    rw [hlen]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hparikh]
  have hiterate : ∀ (n : ℕ),
      (((WordSubstitution.incidenceMatrix σ).map (fun k : ℕ => (k : ℝ)))ᵀ ^ n).mulVec y =
        α ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih,
          smul_smul, ← pow_succ']
  have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty y := by
    rw [Finset.lt_inf'_iff Finset.univ_nonempty]
    intro a ha
    exact hy a
  have hper : ∀ (n : ℕ) (b : A),
      ((WordSubstitution.substituteIterate σ n b).length : ℝ) ≤
        (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ n := by
    intro n b
    have hmapeq :
        (WordSubstitution.incidenceMatrix σ).map (fun k : ℕ => (k : ℝ)) =
          (WordSubstitution.incidenceMatrix σ).map (Nat.castRingHom ℝ) := by
      ext a b
      simp
    have hentry : ∀ a, ((WordSubstitution.incidenceMatrix σ ^ n) a b : ℝ)
        = (((WordSubstitution.incidenceMatrix σ).map
          (fun k : ℕ => (k : ℝ)))ᵀ ^ n) b a := by
      intro a
      rw [hmapeq, ← Matrix.transpose_pow, Matrix.transpose_apply, ← Matrix.map_pow]
      simp [Matrix.transpose_apply, Matrix.map_apply]
    have hev : ∑ a, (((WordSubstitution.incidenceMatrix σ).map
          (fun k : ℕ => (k : ℝ)))ᵀ ^ n) b a * y a = α ^ n * y b := by
      have h := congrFun (hiterate n) b
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h
    have hstep : ((WordSubstitution.substituteIterate σ n b).length : ℝ)
        * Finset.univ.inf' Finset.univ_nonempty y ≤ α ^ n * y b := by
      rw [hcol, Nat.cast_sum, Finset.sum_mul]
      refine (Finset.sum_le_sum (fun a _ => ?_)).trans hev.le
      rw [hentry a]
      exact mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ a))
        (by rw [← hentry a]; positivity)
    calc
      ((WordSubstitution.substituteIterate σ n b).length : ℝ) ≤
          (α ^ n * y b) / Finset.univ.inf' Finset.univ_nonempty y :=
        (le_div_iff₀ hmin).2 hstep
      _ ≤ (α ^ n * Finset.univ.sup' Finset.univ_nonempty y) /
          Finset.univ.inf' Finset.univ_nonempty y := by
        gcongr
        exact Finset.le_sup' _ (Finset.mem_univ b)
      _ = (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ n := by ring
  have hsup : ∀ i ∈ Finset.range p,
      ((Finset.univ.sup fun a =>
        (WordSubstitution.substituteIterate σ i a).length : ℕ) : ℝ) ≤
        (Finset.univ.sup' Finset.univ_nonempty y /
          Finset.univ.inf' Finset.univ_nonempty y) * α ^ i := by
    intro i hi
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_eq_sup'
      Finset.univ_nonempty
      (fun a => (WordSubstitution.substituteIterate σ i a).length)
    rw [ha₀]
    exact_mod_cast hper i a₀
  refine (Finset.sum_le_sum hsup).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hα)]
  ring_nf
  exact le_rfl
  /-
    have he := congrFun (hiterate n) b
    have hweighted :
        ((WordSubstitution.substituteIterate σ n b).length : ℝ) *
            Finset.univ.inf' Finset.univ_nonempty y ≤ α ^ n * y b := by
      rw [hcol, Nat.cast_sum]
      rw [← Matrix.transpose_pow]
      simpa [Matrix.mulVec, Matrix.transpose_apply] using
        (Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ _ (Finset.mem_univ a)) (by positivity)))
    have hmax := Finset.le_sup' y (Finset.mem_univ b)
    rw [le_div_iff₀ hmin]
    nlinarith [hweighted]
    apply le_trans (Finset.sum_le_sum (fun i hi => by
    have hs := Finset.sup_le (s := (Finset.univ : Finset A))
      (fun a ha => hper i a)
    exact_mod_cast hs))
  rw [← Finset.mul_sum, geom_sum_eq (by linarith [hα])]
  -/

end LinearAlgebra
end Foundations
