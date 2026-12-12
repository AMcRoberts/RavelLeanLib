import Foundations.Substitutions.WilsonTick.GaugeFree

/-! The defect ratio of the space-time localized transverse mode.

`SpaceTime` builds `h = d₁ᵀ ω` (`ω = W` on the `(0,1)` faces), exactly gauge-orthogonal, localized,
with volume-independent action. Here its signed Jacobi defect is shown to be small.

* `d1_cv_sq`: `d₁ h` on the five non-trivial planes: on `(0,1)` minus the discrete Laplacian of `W` in
  directions `0, 1`; on `(0,ν), (1,ν)` (`ν = 2, 3`) mixed first differences; `0` on `(2,3)`.
* `Q_curl`: for the product profile `W = f(x₀) f(x₁) f(x₂) f(x₃)`,
  `Q(h) ≤ 4 Δ₂ S³ + 4 Δ² S²` with `Δ = Σ (f t - f (t+1))²`, `S = Σ f²`,
  `Δ₂ = Σ (f(t+1) - 2 f t + f(t-1))²`.
* For the tent of width `2m` (`2m + 2 ≤ n`): `tent_sd` (`Δ₂ ≤ 6`, the tent bends at three points
  only), `tent_diff_ge` (`Δ ≥ m`).
* `curl_ratio`: `Q(h) ≤ (24/m) Σ_e h_e²`, and `curl_defect`: the D-weighted signed Jacobi defect
  `Σ_e D_e h_e (h_e - center(h)_e) = Q(h) ≤ (24/m) ‖h‖²`.

Together with `SpaceTime` (exact transversality, `n`-free action) and `Cartan` (abelian action, zero
commutator), this is the obstruction in its final form: a localized physical mode that survives the
volume-first limit and that the signed center map contracts only by `1 - O(1/m)`, which vanishes at
fixed physical size under refinement (`m = L/a → ∞`).
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The planes `(1,2)`, `(1,3)`, `(2,3)`. -/
def ax12 : PlaqAxes := ⟨(1, 2), by decide⟩
def ax13 : PlaqAxes := ⟨(1, 3), by decide⟩

/-- The curl field, explicitly. -/
def cv (W : Site n → ℝ) (l : Edge (Site n)) : ℝ :=
  if l.2 = 0 then W l.1 - W (l.1 - step 1) else if l.2 = 1 then W (l.1 - step 0) - W l.1 else 0

lemma d1T_eq_cv (W : Site n → ℝ) : d1T (om01 W) = cv W := by
  funext l
  obtain ⟨x, μ⟩ := l
  obtain ⟨h0, h1, h2, h3⟩ := curl_vals W x
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl | rfl
  · rw [h0]; simp [cv]
  · rw [h1]; simp [cv]
  · rw [h2]; simp [cv]
  · rw [h3]; simp [cv]

lemma d1_cv_sq (W : Site n → ℝ) (x : Site n) (q : PlaqAxes) :
    d1 (cv W) (x, q) ^ 2 =
      (if q = ax01 then ((W x - W (x - step 1)) + (W x - W (x + step 0)) -
          (W (x + step 1) - W x) - (W (x - step 0) - W x)) ^ 2 else 0) +
      (if q = ax02 then (W x - W (x - step 1) - (W (x + step 2) - W (x + step 2 - step 1))) ^ 2
        else 0) +
      (if q = ax03 then (W x - W (x - step 1) - (W (x + step 3) - W (x + step 3 - step 1))) ^ 2
        else 0) +
      (if q = ax12 then (W (x - step 0) - W x - (W (x + step 2 - step 0) - W (x + step 2))) ^ 2
        else 0) +
      (if q = ax13 then (W (x - step 0) - W x - (W (x + step 3 - step 0) - W (x + step 3))) ^ 2
        else 0) := by
  rw [d1_expand]
  obtain ⟨⟨a, b⟩, hab⟩ := q
  simp only at hab ⊢
  fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;>
    simp [cv, ax01, ax02, ax03, ax12, ax13] <;> ring

lemma sum_ite5 (G : PlaqAxes → ℝ) (c1 c2 c3 c4 c5 : ℝ)
    (h : ∀ q, G q = (if q = ax01 then c1 else 0) + (if q = ax02 then c2 else 0) +
      (if q = ax03 then c3 else 0) + (if q = ax12 then c4 else 0) + (if q = ax13 then c5 else 0)) :
    ∑ q, G q = c1 + c2 + c3 + c4 + c5 := by
  simp_rw [h]; simp [Finset.sum_add_distrib]

/-- Sums of a function of `x - step i` (shift invariance). -/
lemma sum_sub_shift (G : Site n → ℝ) (a : Site n) : ∑ x, G (x - a) = ∑ x, G x :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

/-- **Quadratic action of the curl mode**. -/
theorem Q_curl (f : Per n → ℝ) :
    Q (d1T (om01 (W4 f))) ≤
      4 * (∑ t, (f (t + 1) - 2 * f t + f (t - 1)) ^ 2) * (∑ t, f t ^ 2) ^ 3 +
        4 * (∑ t, (f t - f (t + 1)) ^ 2) ^ 2 * (∑ t, f t ^ 2) ^ 2 := by
  rw [d1T_eq_cv]
  set S := ∑ t, f t ^ 2
  set Δ := ∑ t, (f t - f (t + 1)) ^ 2
  set D2 := ∑ t, (f (t + 1) - 2 * f t + f (t - 1)) ^ 2
  have hb : ∑ t, (f t - f (t - 1)) ^ 2 = Δ := back_sum f
  have hb' : ∑ t, (f (t - 1) - f t) ^ 2 = Δ := by
    rw [← hb]; exact Finset.sum_congr rfl fun t _ => by ring
  unfold Q
  rw [Fintype.sum_prod_type]
  simp_rw [fun x => sum_ite5 _ _ _ _ _ _ (d1_cv_sq (W4 f) x)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the (0,1) plane
  have p01 : ∑ x : Site n, ((W4 f x - W4 f (x - step 1)) + (W4 f x - W4 f (x + step 0)) -
      (W4 f (x + step 1) - W4 f x) - (W4 f (x - step 0) - W4 f x)) ^ 2 ≤ 4 * D2 * S ^ 3 := by
    have hpt : ∀ x : Site n, ((W4 f x - W4 f (x - step 1)) + (W4 f x - W4 f (x + step 0)) -
        (W4 f (x + step 1) - W4 f x) - (W4 f (x - step 0) - W4 f x)) ^ 2 ≤
        2 * (f (x 0) ^ 2 * (f (x 1 + 1) - 2 * f (x 1) + f (x 1 - 1)) ^ 2 * f (x 2) ^ 2 * f (x 3) ^ 2) +
        2 * ((f (x 0 + 1) - 2 * f (x 0) + f (x 0 - 1)) ^ 2 * f (x 1) ^ 2 * f (x 2) ^ 2 *
          f (x 3) ^ 2) := fun x => by
      have e : (W4 f x - W4 f (x - step 1)) + (W4 f x - W4 f (x + step 0)) -
          (W4 f (x + step 1) - W4 f x) - (W4 f (x - step 0) - W4 f x) =
          -(f (x 0) * (f (x 1 + 1) - 2 * f (x 1) + f (x 1 - 1)) * f (x 2) * f (x 3)) -
            (f (x 0 + 1) - 2 * f (x 0) + f (x 0 - 1)) * f (x 1) * f (x 2) * f (x 3) := by
        simp [W4, step_apply]; ring
      rw [e]
      nlinarith [sq_nonneg (f (x 0) * (f (x 1 + 1) - 2 * f (x 1) + f (x 1 - 1)) * f (x 2) * f (x 3) -
        (f (x 0 + 1) - 2 * f (x 0) + f (x 0 - 1)) * f (x 1) * f (x 2) * f (x 3))]
    refine (Finset.sum_le_sum fun x _ => hpt x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum4 (fun t => f t ^ 2) (fun t => (f (t + 1) - 2 * f t + f (t - 1)) ^ 2)
        (fun t => f t ^ 2) (fun t => f t ^ 2),
      sum4 (fun t => (f (t + 1) - 2 * f t + f (t - 1)) ^ 2) (fun t => f t ^ 2)
        (fun t => f t ^ 2) (fun t => f t ^ 2)]
    ring
  -- the mixed planes
  have p02 : ∑ x : Site n, (W4 f x - W4 f (x - step 1) - (W4 f (x + step 2) -
      W4 f (x + step 2 - step 1))) ^ 2 = S * Δ * Δ * S := by
    have e : ∀ x : Site n, (W4 f x - W4 f (x - step 1) - (W4 f (x + step 2) -
        W4 f (x + step 2 - step 1))) ^ 2 =
        f (x 0) ^ 2 * (f (x 1) - f (x 1 - 1)) ^ 2 * (f (x 2) - f (x 2 + 1)) ^ 2 * f (x 3) ^ 2 :=
      fun x => by simp [W4, step_apply]; ring
    simp_rw [e]
    rw [sum4 (fun t => f t ^ 2) (fun t => (f t - f (t - 1)) ^ 2) (fun t => (f t - f (t + 1)) ^ 2)
      (fun t => f t ^ 2), hb]
  have p03 : ∑ x : Site n, (W4 f x - W4 f (x - step 1) - (W4 f (x + step 3) -
      W4 f (x + step 3 - step 1))) ^ 2 = S * Δ * S * Δ := by
    have e : ∀ x : Site n, (W4 f x - W4 f (x - step 1) - (W4 f (x + step 3) -
        W4 f (x + step 3 - step 1))) ^ 2 =
        f (x 0) ^ 2 * (f (x 1) - f (x 1 - 1)) ^ 2 * f (x 2) ^ 2 * (f (x 3) - f (x 3 + 1)) ^ 2 :=
      fun x => by simp [W4, step_apply]; ring
    simp_rw [e]
    rw [sum4 (fun t => f t ^ 2) (fun t => (f t - f (t - 1)) ^ 2) (fun t => f t ^ 2)
      (fun t => (f t - f (t + 1)) ^ 2), hb]
  have p12 : ∑ x : Site n, (W4 f (x - step 0) - W4 f x - (W4 f (x + step 2 - step 0) -
      W4 f (x + step 2))) ^ 2 = Δ * S * Δ * S := by
    have e : ∀ x : Site n, (W4 f (x - step 0) - W4 f x - (W4 f (x + step 2 - step 0) -
        W4 f (x + step 2))) ^ 2 =
        (f (x 0 - 1) - f (x 0)) ^ 2 * f (x 1) ^ 2 * (f (x 2) - f (x 2 + 1)) ^ 2 * f (x 3) ^ 2 :=
      fun x => by simp [W4, step_apply]; ring
    simp_rw [e]
    rw [sum4 (fun t => (f (t - 1) - f t) ^ 2) (fun t => f t ^ 2) (fun t => (f t - f (t + 1)) ^ 2)
      (fun t => f t ^ 2), hb']
  have p13 : ∑ x : Site n, (W4 f (x - step 0) - W4 f x - (W4 f (x + step 3 - step 0) -
      W4 f (x + step 3))) ^ 2 = Δ * S * S * Δ := by
    have e : ∀ x : Site n, (W4 f (x - step 0) - W4 f x - (W4 f (x + step 3 - step 0) -
        W4 f (x + step 3))) ^ 2 =
        (f (x 0 - 1) - f (x 0)) ^ 2 * f (x 1) ^ 2 * f (x 2) ^ 2 * (f (x 3) - f (x 3 + 1)) ^ 2 :=
      fun x => by simp [W4, step_apply]; ring
    simp_rw [e]
    rw [sum4 (fun t => (f (t - 1) - f t) ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2)
      (fun t => (f t - f (t + 1)) ^ 2), hb']
  rw [p02, p03, p12, p13]
  nlinarith [p01]

/-! ### The tent: second differences and the lower step count -/

lemma tent_high (m k : ℕ) (h1 : m ≤ k) (h2 : k ≤ 2 * m) : tent m k = 2 * m - k := by
  unfold tent
  have a : (m : ℝ) ≤ k := by exact_mod_cast h1
  have b : (k : ℝ) ≤ 2 * m := by exact_mod_cast h2
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma sd_bound (m : ℕ) (hm : 1 ≤ m) (i : ℕ) :
    (tent m (i + 2) - 2 * tent m (i + 1) + tent m i) ^ 2 ≤
      (if i + 1 = m then 4 else 0) + (if i + 1 = 2 * m then 1 else 0) := by
  rcases lt_trichotomy (i + 1) m with h | h | h
  · rw [tent_low m (i + 2) (by omega), tent_low m (i + 1) (by omega), tent_low m i (by omega),
      if_neg (by omega), if_neg (by omega)]
    push_cast; ring_nf; norm_num
  · rw [tent_high m (i + 2) (by omega) (by omega), tent_low m (i + 1) (by omega),
      tent_low m i (by omega), if_pos h, if_neg (by omega)]
    have : (m : ℝ) = i + 1 := by exact_mod_cast h.symm
    push_cast; rw [this]; norm_num
    try ring_nf
    try norm_num
  · rcases lt_trichotomy (i + 1) (2 * m) with h' | h' | h'
    · rw [tent_high m (i + 2) (by omega) (by omega), tent_high m (i + 1) (by omega) (by omega),
        tent_high m i (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; ring_nf; norm_num
    · rw [tent_zero_of m (i + 2) (by omega), tent_zero_of m (i + 1) (by omega),
        tent_high m i (by omega) (by omega), if_neg (by omega), if_pos h']
      have : (2 * m : ℝ) = i + 1 := by exact_mod_cast h'.symm
      push_cast; rw [this]; norm_num
    · rw [tent_zero_of m (i + 2) (by omega), tent_zero_of m (i + 1) (by omega),
        tent_zero_of m i (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num

/-- **Second differences of the tent**: `Δ₂ ≤ 6`. -/
theorem tent_sd (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    ∑ t : Per n, (tent m (t + 1).val - 2 * tent m t.val + tent m (t - 1).val) ^ 2 ≤ 6 := by
  have : Fact (1 < (n : ℕ)) := ⟨by omega⟩
  -- reindex `t ↦ t + 1`
  have hre : ∑ t : Per n, (tent m (t + 1).val - 2 * tent m t.val + tent m (t - 1).val) ^ 2 =
      ∑ t : Per n, (tent m (t + 1 + 1).val - 2 * tent m (t + 1).val + tent m t.val) ^ 2 :=
    (Fintype.sum_equiv (Equiv.addRight (1 : Per n)) _ _ fun t => by simp).symm
  rw [hre]
  have hval : ∀ t : Per n, (t + 1).val = (t.val + 1) % (n : ℕ) := fun t => by
    rw [ZMod.val_add, ZMod.val_one]
  simp_rw [hval]
  rw [sum_zmod (fun k => (tent m ((((k + 1) % (n : ℕ)) + 1) % (n : ℕ)) -
    2 * tent m ((k + 1) % (n : ℕ)) + tent m k) ^ 2)]
  have hpt : ∀ k ∈ range (n : ℕ), (tent m ((((k + 1) % (n : ℕ)) + 1) % (n : ℕ)) -
      2 * tent m ((k + 1) % (n : ℕ)) + tent m k) ^ 2 ≤
      (if k = m - 1 then 4 else 0) + (if k = 2 * m - 1 then 1 else 0) +
        (if k = (n : ℕ) - 1 then 1 else 0) := fun k hk => by
    rw [Finset.mem_range] at hk
    rcases Nat.lt_or_ge (k + 2) (n : ℕ) with h | h
    · rw [Nat.mod_eq_of_lt (show k + 1 < (n : ℕ) by omega), Nat.mod_eq_of_lt h]
      have := sd_bound m hm k
      rw [show k + 1 + 1 = k + 2 by ring]
      have e1 : (k + 1 = m) ↔ (k = m - 1) := by omega
      have e2 : (k + 1 = 2 * m) ↔ (k = 2 * m - 1) := by omega
      simp only [e1, e2] at this
      have : (0 : ℝ) ≤ if k = (n : ℕ) - 1 then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · rcases Nat.lt_or_ge (k + 1) (n : ℕ) with h' | h'
      · -- k = n - 2
        rw [Nat.mod_eq_of_lt h', show k + 1 + 1 = (n : ℕ) by omega, Nat.mod_self, tent_zero,
          tent_zero_of m (k + 1) (by omega), tent_zero_of m k (by omega)]
        have : (0 : ℝ) ≤ (if k = m - 1 then 4 else 0) + (if k = 2 * m - 1 then 1 else 0) +
            (if k = (n : ℕ) - 1 then 1 else 0) := by split_ifs <;> norm_num
        simpa using this
      · -- k = n - 1
        have hk1 : k = (n : ℕ) - 1 := by omega
        rw [show k + 1 = (n : ℕ) by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega),
          tent_zero, tent_low m 1 hm, tent_zero_of m k (by omega), if_pos hk1]
        have : (0 : ℝ) ≤ (if k = m - 1 then 4 else 0) + (if k = 2 * m - 1 then 1 else 0) := by
          split_ifs <;> norm_num
        norm_num; linarith
  refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (by rw [Finset.mem_range]; omega),
    if_pos (by rw [Finset.mem_range]; omega), if_pos (by rw [Finset.mem_range]; omega)]
  norm_num

/-- The rising half of the tent: `Δ ≥ m`. -/
theorem tent_diff_ge (m : ℕ) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    (m : ℝ) ≤ ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero]; exact Finset.sum_nonneg fun t _ => sq_nonneg _
  have : Fact (1 < (n : ℕ)) := ⟨by omega⟩
  have hval : ∀ t : Per n, (t + 1).val = (t.val + 1) % (n : ℕ) := fun t => by
    rw [ZMod.val_add, ZMod.val_one]
  simp_rw [hval]
  rw [sum_zmod (fun k => (tent m k - tent m ((k + 1) % (n : ℕ))) ^ 2)]
  have hsub : range m ⊆ range (n : ℕ) := Finset.range_subset_range.mpr (by omega)
  calc (m : ℝ) = ∑ k ∈ range m, (tent m k - tent m ((k + 1) % (n : ℕ))) ^ 2 := by
        have hterm : ∀ k ∈ range m, (tent m k - tent m ((k + 1) % (n : ℕ))) ^ 2 = 1 := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [Nat.mod_eq_of_lt (show k + 1 < (n : ℕ) by omega), tent_low m k (by omega),
            tent_low m (k + 1) (by omega)]
          push_cast; ring
        rw [Finset.sum_congr rfl hterm]
        simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- **Defect ratio of the localized transverse mode**: `Q(h) ≤ (24/m) Σ_e h_e²`. -/
theorem curl_ratio (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    Q (d1T (om01 (W4 fun t : Per n => tent m t.val))) ≤
      24 / (m : ℝ) * ∑ e, d1T (om01 (W4 fun t : Per n => tent m t.val)) e ^ 2 := by
  rw [curl_norm]
  refine (Q_curl _).trans ?_
  set S := ∑ t : Per n, tent m t.val ^ 2
  set Δ := ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2
  set D2 := ∑ t : Per n, (tent m (t + 1).val - 2 * tent m t.val + tent m (t - 1).val) ^ 2
  have hD2 : D2 ≤ 6 := tent_sd m hm hn
  have hΔl : (m : ℝ) ≤ Δ := tent_diff_ge m (by omega)
  have hΔu : Δ ≤ 2 * m := tent_diff m hm (by omega)
  have hS : (m : ℝ) ^ 3 / 3 ≤ S := tent_mass m hm (by omega)
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hS3 : 0 ≤ S ^ 3 := pow_nonneg hS0 3
  -- `4 Δ₂ S³ ≤ (24/m) Δ S³`
  have t1 : 4 * D2 * S ^ 3 ≤ 24 / (m : ℝ) * Δ * S ^ 3 := by
    have : 4 * D2 ≤ 24 / (m : ℝ) * Δ := by
      have : 24 / (m : ℝ) * m ≤ 24 / (m : ℝ) * Δ :=
        mul_le_mul_of_nonneg_left hΔl (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    nlinarith
  -- `4 Δ² S² ≤ (24/m) Δ S³`
  have t2 : 4 * Δ ^ 2 * S ^ 2 ≤ 24 / (m : ℝ) * Δ * S ^ 3 := by
    have hΔ0 : 0 ≤ Δ := by linarith
    have key : 4 * Δ ≤ 24 / (m : ℝ) * S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (m : ℝ)]
    have hS2 : 0 ≤ Δ * S ^ 2 := mul_nonneg hΔ0 (sq_nonneg S)
    nlinarith [mul_le_mul_of_nonneg_right key hS2]
  calc 4 * D2 * S ^ 3 + 4 * Δ ^ 2 * S ^ 2 ≤ 24 / (m : ℝ) * Δ * S ^ 3 + 24 / (m : ℝ) * Δ * S ^ 3 :=
        add_le_add t1 t2
    _ = 24 / (m : ℝ) * (2 * Δ * S ^ 3) := by ring

/-- **The obstruction, final form**: the D-weighted signed Jacobi defect of the localized transverse
mode is at most `(24/m) ‖h‖²`. -/
theorem curl_defect (hn2 : 2 ≤ (n : ℕ)) (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 2 ≤ (n : ℕ)) :
    ∑ e : Edge (Site n), D e * d1T (om01 (W4 fun t : Per n => tent m t.val)) e *
        (d1T (om01 (W4 fun t : Per n => tent m t.val)) e -
          center (d1T (om01 (W4 fun t : Per n => tent m t.val))) e) ≤
      24 / (m : ℝ) * ∑ e, d1T (om01 (W4 fun t : Per n => tent m t.val)) e ^ 2 := by
  rw [jacobi_defect _ (D_ne hn2)]
  exact curl_ratio m hm hn

end

end Foundations.Substitutions.WilsonTick.Orient
