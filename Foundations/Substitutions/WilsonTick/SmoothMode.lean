import Foundations.Substitutions.WilsonTick.CurlRatio

/-! The defect comparison under refinement: removing the kink artifact.

**Test.** `CurlRatio.curl_ratio` gives a defect `≤ 24/m` for the tent profile. The `1/m` comes from
the three kinks of the tent (`Δ₂ ≤ 6` does not shrink): summed over the `T/a ∼ k m` steps of a fixed
physical time it is `O(k)`, which would look like a finite-time contraction. It is an artifact of the
profile, not a property of the mode.

**Changed comparison.** Use the `C¹` profile `g(k) = (k (2m - k))²` on `[0, 2m]` (zero outside).
* `qf_d1`: `|g(k+1) - g(k)| ≤ 8 m³`; `qf_d2`: `|D²g| ≤ 10 m²`, and `D²g = 0` beyond the support.
* `qf_D2`: `Δ₂ ≤ 216 m⁵`; `qf_Δ_ge`: `Δ ≥ m⁷` (telescoping and Cauchy–Schwarz); `qf_Δ_le`:
  `Δ ≤ 128 m⁷`; `qf_S`: `S ≥ m⁹/5`.
* `smooth_ratio`: `Q(h) ≤ (1712/m²) Σ_e h_e²`; `smooth_defect`: the D-weighted signed Jacobi defect of the
  localized transverse mode is `≤ (1712/m²) ‖h‖²`.
* `defect_budget`: over `N = k m` steps (a fixed physical time `T = k L` at mesh `a = L/m`) the summed
  defect is `≤ 1712 k / m → 0`: no fixed-physical-time contraction of this mode comes from the
  signed center map, at any order of the limits (all bounds are free of the periodic volume `n`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The smooth bump polynomial. -/
def gq (m k : ℕ) : ℝ := ((k : ℝ) * (2 * m - k)) ^ 2

/-- The `C¹` profile. -/
def qf (m k : ℕ) : ℝ := if k ≤ 2 * m then gq m k else 0

lemma qf_zero_of (m k : ℕ) (hk : 2 * m ≤ k) : qf m k = 0 := by
  unfold qf gq
  split_ifs with h
  · have : k = 2 * m := le_antisymm h hk
    subst this; push_cast; ring
  · rfl

lemma qf_zero (m : ℕ) : qf m 0 = 0 := by simp [qf, gq]

lemma qf_low (m k : ℕ) (hk : k ≤ 2 * m) : qf m k = gq m k := by simp [qf, hk]

lemma qf_d1 (m k : ℕ) (hm : 1 ≤ m) : |qf m (k + 1) - qf m k| ≤ 8 * (m : ℝ) ^ 3 := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.lt_or_ge k (2 * m) with h | h
  · rw [qf_low m (k + 1) (by omega), qf_low m k (by omega)]
    unfold gq
    set a : ℝ := (k : ℝ)
    set M : ℝ := (m : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg k
    have ha2 : a + 1 ≤ 2 * M := by
      have : k + 1 ≤ 2 * m := h
      simp only [a, M]; exact_mod_cast this
    have e : ((((k + 1 : ℕ) : ℝ)) * (2 * M - ((k + 1 : ℕ) : ℝ))) ^ 2 - (a * (2 * M - a)) ^ 2 =
        (2 * M - 2 * a - 1) * (2 * (a * (2 * M - a)) + 2 * M - 2 * a - 1) := by
      push_cast; ring
    rw [e, abs_mul]
    have h1 : |2 * M - 2 * a - 1| ≤ 2 * M := by rw [abs_le]; constructor <;> linarith
    have hu0 : 0 ≤ a * (2 * M - a) := mul_nonneg ha (by linarith)
    have hu1 : a * (2 * M - a) ≤ M ^ 2 := by nlinarith [sq_nonneg (a - M)]
    have h2 : |2 * (a * (2 * M - a)) + 2 * M - 2 * a - 1| ≤ 4 * M ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |2 * M - 2 * a - 1| * |2 * (a * (2 * M - a)) + 2 * M - 2 * a - 1| ≤ 2 * M * (4 * M ^ 2) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
      _ = 8 * M ^ 3 := by ring
  · rw [qf_zero_of m (k + 1) (by omega), qf_zero_of m k h]; simp; try positivity

lemma qf_d2 (m i : ℕ) (hm : 1 ≤ m) :
    |qf m (i + 2) - 2 * qf m (i + 1) + qf m i| ≤ 10 * (m : ℝ) ^ 2 := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases Nat.lt_or_ge (i + 2) (2 * m + 1) with h | h
  · rw [qf_low m (i + 2) (by omega), qf_low m (i + 1) (by omega), qf_low m i (by omega)]
    unfold gq
    set c : ℝ := ((i + 1 : ℕ) : ℝ)
    have hc1 : 1 ≤ c := by simp [c]
    have hc2 : c + 1 ≤ 2 * (m : ℝ) := by
      have : i + 2 ≤ 2 * m := by omega
      simp only [c]; push_cast; exact_mod_cast this
    have e : (((i + 2 : ℕ) : ℝ) * (2 * (m : ℝ) - ((i + 2 : ℕ) : ℝ))) ^ 2 -
        2 * ((((i + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) - ((i + 1 : ℕ) : ℝ))) ^ 2 +
        (((i : ℕ) : ℝ) * (2 * (m : ℝ) - ((i : ℕ) : ℝ))) ^ 2 =
        12 * c ^ 2 - 24 * (m : ℝ) * c + 8 * (m : ℝ) ^ 2 + 2 := by
      simp only [c]; push_cast; ring
    rw [e, abs_le]
    have hcm : c * (2 * (m : ℝ) - c) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (c - m)]
    have hcm0 : 0 ≤ c * (2 * (m : ℝ) - c) := mul_nonneg (by linarith) (by linarith)
    constructor <;> nlinarith
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · -- `i + 2 = 2m + 1`
      rw [qf_zero_of m (i + 2) (by omega), qf_zero_of m (i + 1) (by omega), qf_low m i (by omega)]
      unfold gq
      have hi : (i : ℝ) = 2 * m - 1 := by
        have : i + 1 = 2 * m := by omega
        have : ((i + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by rw [this]
        push_cast at this; linarith
      rw [hi]
      have e : (0 : ℝ) - 2 * 0 + ((2 * (m : ℝ) - 1) * (2 * m - (2 * m - 1))) ^ 2 =
          (2 * (m : ℝ) - 1) ^ 2 := by ring
      rw [e, abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · rw [qf_zero_of m (i + 2) (by omega), qf_zero_of m (i + 1) (by omega),
        qf_zero_of m i (by omega)]
      simp; try positivity

lemma qf_d2_zero (m i : ℕ) (hi : 2 * m ≤ i) : qf m (i + 2) - 2 * qf m (i + 1) + qf m i = 0 := by
  rw [qf_zero_of m (i + 2) (by omega), qf_zero_of m (i + 1) (by omega), qf_zero_of m i hi]; ring

/-! ### The one-dimensional sums -/

lemma pow4_sum (M : ℕ) : (M : ℝ) ^ 5 ≤ 5 * ∑ k ∈ range (M + 1), (k : ℝ) ^ 4 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [sq_nonneg (M : ℝ), mul_nonneg hM (sq_nonneg (M : ℝ)), pow_nonneg hM 3, pow_nonneg hM 4]

/-- `S ≥ m⁹ / 5`. -/
theorem qf_S (m : ℕ) (hn : m + 1 ≤ (n : ℕ)) :
    (m : ℝ) ^ 9 / 5 ≤ ∑ t : Per n, qf m t.val ^ 2 := by
  rw [sum_zmod (fun k => qf m k ^ 2)]
  have hsub : range (m + 1) ⊆ range (n : ℕ) := Finset.range_subset_range.mpr hn
  have hpt : ∀ k ∈ range (m + 1), (m : ℝ) ^ 4 * (k : ℝ) ^ 4 ≤ qf m k ^ 2 := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [qf_low m k (by omega)]
    unfold gq
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
    have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) * m ≤ k * (2 * m - k) := by nlinarith
    have h1 : (0 : ℝ) ≤ k * m := by positivity
    have := pow_le_pow_left₀ h1 this 4
    calc (m : ℝ) ^ 4 * (k : ℝ) ^ 4 = ((k : ℝ) * m) ^ 4 := by ring
      _ ≤ _ := by rw [show (((k : ℝ) * (2 * m - k)) ^ 2) ^ 2 = ((k : ℝ) * (2 * m - k)) ^ 4 by ring]
                  exact this
  have hp := pow4_sum m
  calc (m : ℝ) ^ 9 / 5 = (m : ℝ) ^ 4 * ((m : ℝ) ^ 5 / 5) := by ring
    _ ≤ (m : ℝ) ^ 4 * ∑ k ∈ range (m + 1), (k : ℝ) ^ 4 := by gcongr; linarith
    _ = ∑ k ∈ range (m + 1), (m : ℝ) ^ 4 * (k : ℝ) ^ 4 := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ range (m + 1), qf m k ^ 2 := Finset.sum_le_sum hpt
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

lemma val_succ_mod (t : Per n) (h : 1 < (n : ℕ)) : (t + 1).val = (t.val + 1) % (n : ℕ) := by
  have : Fact (1 < (n : ℕ)) := ⟨h⟩
  rw [ZMod.val_add, ZMod.val_one]

/-- `Δ ≤ 128 m⁷`. -/
theorem qf_Δ_le (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    ∑ t : Per n, (qf m t.val - qf m (t + 1).val) ^ 2 ≤ 128 * (m : ℝ) ^ 7 := by
  simp_rw [fun t : Per n => val_succ_mod t (by omega)]
  rw [sum_zmod (fun k => (qf m k - qf m ((k + 1) % (n : ℕ))) ^ 2)]
  have hpt : ∀ k ∈ range (n : ℕ), (qf m k - qf m ((k + 1) % (n : ℕ))) ^ 2 ≤
      if k < 2 * m then 64 * (m : ℝ) ^ 6 else 0 := fun k hk => by
    rw [Finset.mem_range] at hk
    rcases Nat.lt_or_ge (k + 1) (n : ℕ) with h | h
    · rw [Nat.mod_eq_of_lt h]
      split_ifs with h2
      · have := qf_d1 m k hm
        rw [abs_sub_comm] at this
        have h0 := abs_nonneg (qf m k - qf m (k + 1))
        calc (qf m k - qf m (k + 1)) ^ 2 = |qf m k - qf m (k + 1)| ^ 2 := (sq_abs _).symm
          _ ≤ (8 * (m : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ h0 this 2
          _ = 64 * (m : ℝ) ^ 6 := by ring
      · push Not at h2
        rw [qf_zero_of m k h2, qf_zero_of m (k + 1) (by omega)]; simp
    · rw [show k + 1 = (n : ℕ) by omega, Nat.mod_self, qf_zero, qf_zero_of m k (by omega)]
      split_ifs <;> simp; try positivity
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [← Finset.sum_filter]
  have : (range (n : ℕ)).filter (· < 2 * m) = range (2 * m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- `Δ ≥ m⁷` (telescoping and Cauchy–Schwarz on the rising part). -/
theorem qf_Δ_ge (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    (m : ℝ) ^ 7 ≤ ∑ t : Per n, (qf m t.val - qf m (t + 1).val) ^ 2 := by
  simp_rw [fun t : Per n => val_succ_mod t (by omega)]
  rw [sum_zmod (fun k => (qf m k - qf m ((k + 1) % (n : ℕ))) ^ 2)]
  have hsub : range m ⊆ range (n : ℕ) := Finset.range_subset_range.mpr (by omega)
  have hterm : ∀ k ∈ range m, (qf m k - qf m ((k + 1) % (n : ℕ))) ^ 2 =
      (qf m (k + 1) - qf m k) ^ 2 := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [Nat.mod_eq_of_lt (show k + 1 < (n : ℕ) by omega)]; ring
  have htel : ∑ k ∈ range m, (qf m (k + 1) - qf m k) = (m : ℝ) ^ 4 := by
    rw [Finset.sum_range_sub (fun k => qf m k), qf_zero, qf_low m m (by omega)]
    unfold gq; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := range m) (f := fun k => qf m (k + 1) - qf m k)
  rw [htel, Finset.card_range] at hcs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlow : (m : ℝ) ^ 7 ≤ ∑ k ∈ range m, (qf m (k + 1) - qf m k) ^ 2 := by
    have : ((m : ℝ) ^ 4) ^ 2 ≤ m * ∑ k ∈ range m, (qf m (k + 1) - qf m k) ^ 2 := by
      exact_mod_cast hcs
    have e : ((m : ℝ) ^ 4) ^ 2 = m * (m : ℝ) ^ 7 := by ring
    rw [e] at this
    exact le_of_mul_le_mul_left this hm0
  calc (m : ℝ) ^ 7 ≤ ∑ k ∈ range m, (qf m (k + 1) - qf m k) ^ 2 := hlow
    _ = ∑ k ∈ range m, (qf m k - qf m ((k + 1) % (n : ℕ))) ^ 2 :=
        (Finset.sum_congr rfl hterm).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- `Δ₂ ≤ 216 m⁵`. -/
theorem qf_D2 (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    ∑ t : Per n, (qf m (t + 1).val - 2 * qf m t.val + qf m (t - 1).val) ^ 2 ≤ 216 * (m : ℝ) ^ 5 := by
  have hre : ∑ t : Per n, (qf m (t + 1).val - 2 * qf m t.val + qf m (t - 1).val) ^ 2 =
      ∑ t : Per n, (qf m (t + 1 + 1).val - 2 * qf m (t + 1).val + qf m t.val) ^ 2 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Per n)) _ _ fun t => by simp).symm
  rw [hre]
  simp_rw [fun t : Per n => val_succ_mod t (by omega)]
  rw [sum_zmod (fun k => (qf m ((((k + 1) % (n : ℕ)) + 1) % (n : ℕ)) -
    2 * qf m ((k + 1) % (n : ℕ)) + qf m k) ^ 2)]
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpt : ∀ k ∈ range (n : ℕ), (qf m ((((k + 1) % (n : ℕ)) + 1) % (n : ℕ)) -
      2 * qf m ((k + 1) % (n : ℕ)) + qf m k) ^ 2 ≤
      (if k < 2 * m then 100 * (m : ℝ) ^ 4 else 0) +
        (if k = (n : ℕ) - 1 then 16 * (m : ℝ) ^ 4 else 0) := fun k hk => by
    rw [Finset.mem_range] at hk
    have hnn1 : (0 : ℝ) ≤ if k = (n : ℕ) - 1 then 16 * (m : ℝ) ^ 4 else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if k < 2 * m then 100 * (m : ℝ) ^ 4 else 0 := by
      split_ifs <;> positivity
    rcases Nat.lt_or_ge (k + 2) (n : ℕ) with h | h
    · rw [Nat.mod_eq_of_lt (show k + 1 < (n : ℕ) by omega), Nat.mod_eq_of_lt h,
        show k + 1 + 1 = k + 2 by ring]
      have hb : (qf m (k + 2) - 2 * qf m (k + 1) + qf m k) ^ 2 ≤
          if k < 2 * m then 100 * (m : ℝ) ^ 4 else 0 := by
        split_ifs with h2
        · have := qf_d2 m k hm
          have h0 := abs_nonneg (qf m (k + 2) - 2 * qf m (k + 1) + qf m k)
          calc _ = |qf m (k + 2) - 2 * qf m (k + 1) + qf m k| ^ 2 := (sq_abs _).symm
            _ ≤ (10 * (m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 this 2
            _ = _ := by ring
        · push Not at h2
          rw [qf_d2_zero m k h2]; simp
      linarith
    · rcases Nat.lt_or_ge (k + 1) (n : ℕ) with h' | h'
      · rw [Nat.mod_eq_of_lt h', show k + 1 + 1 = (n : ℕ) by omega, Nat.mod_self, qf_zero,
          qf_zero_of m (k + 1) (by omega), qf_zero_of m k (by omega)]
        simp only [sub_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        linarith
      · have hk1 : k = (n : ℕ) - 1 := by omega
        rw [show k + 1 = (n : ℕ) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega),
          qf_zero, qf_zero_of m k (by omega), if_pos hk1, if_neg (by omega), qf_low m 1 (by omega)]
        unfold gq
        have e : ((((1 : ℕ) : ℝ) * (2 * m - ((1 : ℕ) : ℝ))) ^ 2 - 2 * 0 + 0) ^ 2 =
            (2 * (m : ℝ) - 1) ^ 4 := by push_cast; ring
        rw [e]
        have h1 : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
        have h2 : 2 * (m : ℝ) - 1 ≤ 2 * m := by linarith
        have := pow_le_pow_left₀ h1 h2 4
        nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq',
    if_pos (by rw [Finset.mem_range]; omega)]
  have : (range (n : ℕ)).filter (· < 2 * m) = range (2 * m) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) hM 4,
    mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 16 * (m : ℝ) ^ 4)]

/-! ### The smooth defect ratio -/

/-- **Smooth defect ratio**: `Q(h) ≤ (1712/m²) Σ_e h_e²`. -/
theorem smooth_ratio (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    Q (d1T (om01 (W4 fun t : Per n => qf m t.val))) ≤
      1712 / (m : ℝ) ^ 2 * ∑ e, d1T (om01 (W4 fun t : Per n => qf m t.val)) e ^ 2 := by
  rw [curl_norm]
  refine (Q_curl _).trans ?_
  set S := ∑ t : Per n, qf m t.val ^ 2
  set Δ := ∑ t : Per n, (qf m t.val - qf m (t + 1).val) ^ 2
  set D2 := ∑ t : Per n, (qf m (t + 1).val - 2 * qf m t.val + qf m (t - 1).val) ^ 2
  have hD2 : D2 ≤ 216 * (m : ℝ) ^ 5 := qf_D2 m hm hn
  have hΔl : (m : ℝ) ^ 7 ≤ Δ := qf_Δ_ge m hm (by omega)
  have hΔu : Δ ≤ 128 * (m : ℝ) ^ 7 := qf_Δ_le m hm (by omega)
  have hS : (m : ℝ) ^ 9 / 5 ≤ S := qf_S m (by omega)
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hΔ0 : 0 ≤ Δ := by have : 0 < (m : ℝ) ^ 7 := by positivity
                         linarith
  have hS3 : 0 ≤ S ^ 3 := pow_nonneg hS0 3
  -- `4 Δ₂ ≤ (864 / m²) Δ`
  have t1 : 4 * D2 ≤ 864 / (m : ℝ) ^ 2 * Δ := by
    have : 864 / (m : ℝ) ^ 2 * (m : ℝ) ^ 7 = 864 * (m : ℝ) ^ 5 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hΔl (by positivity : (0 : ℝ) ≤ 864 / (m : ℝ) ^ 2)
    rw [this] at h2
    linarith
  -- `4 Δ ≤ (2560 / m²) S`
  have t2 : 4 * Δ ≤ 2560 / (m : ℝ) ^ 2 * S := by
    have : 2560 / (m : ℝ) ^ 2 * ((m : ℝ) ^ 9 / 5) = 512 * (m : ℝ) ^ 7 := by field_simp; try ring
    have h2 := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ 2560 / (m : ℝ) ^ 2)
    rw [this] at h2
    linarith
  have e1 : 4 * D2 * S ^ 3 ≤ 864 / (m : ℝ) ^ 2 * Δ * S ^ 3 := by
    have := mul_le_mul_of_nonneg_right t1 hS3; linarith
  have e2 : 4 * Δ ^ 2 * S ^ 2 ≤ 2560 / (m : ℝ) ^ 2 * Δ * S ^ 3 := by
    have hDS : 0 ≤ Δ * S ^ 2 := mul_nonneg hΔ0 (sq_nonneg S)
    have := mul_le_mul_of_nonneg_right t2 hDS
    nlinarith
  calc 4 * D2 * S ^ 3 + 4 * Δ ^ 2 * S ^ 2 ≤ 864 / (m : ℝ) ^ 2 * Δ * S ^ 3 +
        2560 / (m : ℝ) ^ 2 * Δ * S ^ 3 := add_le_add e1 e2
    _ = 1712 / (m : ℝ) ^ 2 * (2 * Δ * S ^ 3) := by ring

/-- **Smooth signed Jacobi defect** of the localized transverse mode. -/
theorem smooth_defect (hn2 : 2 ≤ (n : ℕ)) (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    ∑ e : Edge (Site n), D e * d1T (om01 (W4 fun t : Per n => qf m t.val)) e *
        (d1T (om01 (W4 fun t : Per n => qf m t.val)) e -
          center (d1T (om01 (W4 fun t : Per n => qf m t.val))) e) ≤
      1712 / (m : ℝ) ^ 2 * ∑ e, d1T (om01 (W4 fun t : Per n => qf m t.val)) e ^ 2 := by
  rw [jacobi_defect _ (D_ne hn2)]
  exact smooth_ratio m hm hn

/-- **Fixed physical time budget**: `N = k m` steps of per-step defect `≤ 1712/m²` add up to
`≤ 1712 k / m`, which tends to `0` under refinement. -/
theorem defect_budget (k m : ℕ) (hm : 1 ≤ m) :
    ((k * m : ℕ) : ℝ) * (1712 / (m : ℝ) ^ 2) = 1712 * k / m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

end

end Foundations.Substitutions.WilsonTick.Orient
