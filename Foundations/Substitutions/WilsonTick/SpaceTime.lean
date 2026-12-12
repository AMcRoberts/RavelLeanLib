import Foundations.Substitutions.WilsonTick.LocalMode

/-! The localized obstruction under the full order of limits.

**Test.** `LocalMode` normalizes the static mode per slice. Its total action is `n` times that:
`static_weight`: for `|ε| · 2m³ ≤ π`,
`energy (cartan (ε h_static)) ≥ (6/π²) ε² n S²` and `bare β ≤ exp (-(6/π²) β ε² n S²)`, so the static
mode carries no weight when the periodic volume (including the static direction) goes to infinity
first. The per-slice comparison does not survive the order of limits.

**Changed comparison.** Localize in space-time and keep exact transversality: `h = d₁ᵀ ω`
(`d1T`).
* `d1T_transverse`: `⟪d₁ᵀ ω, d₀ λ⟫ = ⟪ω, d₁ d₀ λ⟫ = 0` for every `ω, λ`: exactly in the gauge quotient.
* `Q_le`: for every link field, `Q(h) ≤ 64 Σ_e h_e²` (n-free).
* `curl_vals`: for `ω` supported on `(0,1)` faces with profile `W`, `h(x,0) = W(x) - W(x - e₁)`,
  `h(x,1) = W(x - e₀) - W(x)`, `h = 0` in directions `2, 3` (a discrete curl).
* `curl_norm`: for `W = f(x₀) f(x₁) f(x₂) f(x₃)`, `Σ_e h_e² = 2 Δ S³` (no `n`).
* `curl_energy`: the actual SU(2) Wilson action of `cartan (ε h)` is at most `64 ε² Δ S³`, finite and
  independent of the periodic volume: this mode survives the volume-first limit.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The static mode loses its weight -/

lemma tent_le (m k : ℕ) : tent m k ≤ m := by
  unfold tent
  refine max_le (by positivity) ?_
  rcases le_total k m with h | h
  · exact (min_le_left _ _).trans (by exact_mod_cast h)
  · refine (min_le_right _ _).trans ?_
    have : (m : ℝ) ≤ k := by exact_mod_cast h
    linarith

lemma tent_nonneg (m k : ℕ) : 0 ≤ tent m k := le_max_left _ _

lemma F3_abs (m : ℕ) (x : Site n) : |F3 (fun t : Per n => tent m t.val) x| ≤ (m : ℝ) ^ 3 := by
  unfold F3
  have a1 := tent_nonneg m (x 1).val
  have a2 := tent_nonneg m (x 2).val
  have a3 := tent_nonneg m (x 3).val
  have b1 := tent_le m (x 1).val
  have b2 := tent_le m (x 2).val
  have b3 := tent_le m (x 3).val
  show |tent m (x 1).val * tent m (x 2).val * tent m (x 3).val| ≤ (m : ℝ) ^ 3
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg a1 a2) a3)]
  calc tent m (x 1).val * tent m (x 2).val * tent m (x 3).val ≤ (m : ℝ) * m * m := by gcongr
    _ = _ := by ring

lemma d1_loc3_bound (m : ℕ) (p : Face (Per n)) :
    d1 (loc3 fun t : Per n => tent m t.val) p ^ 2 ≤ (2 * (m : ℝ) ^ 3) ^ 2 := by
  obtain ⟨x, q⟩ := p
  rw [d1_loc3_sq]
  have hb : ∀ y z : Site n, (F3 (fun t : Per n => tent m t.val) y -
      F3 (fun t : Per n => tent m t.val) z) ^ 2 ≤ (2 * (m : ℝ) ^ 3) ^ 2 := fun y z => by
    have := F3_abs m y; have := F3_abs m z
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have h12 : ax01 ≠ ax02 := by decide
  have h13 : ax01 ≠ ax03 := by decide
  have h23 : ax02 ≠ ax03 := by decide
  by_cases a : q = ax01
  · subst a; simp [h12, h13]; exact hb _ _
  · by_cases b : q = ax02
    · subst b; simp [Ne.symm h12, h23]; exact hb _ _
    · by_cases c : q = ax03
      · subst c; simp [Ne.symm h13, Ne.symm h23]; exact hb _ _
      · simp [a, b, c]

lemma tent_step_one (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    1 ≤ ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2 := by
  have : Fact (1 < (n : ℕ)) := ⟨by omega⟩
  have h0 : ((0 : Per n) + 1).val = 1 := by rw [zero_add, ZMod.val_one]
  have hterm : (tent m (0 : Per n).val - tent m ((0 : Per n) + 1).val) ^ 2 = 1 := by
    rw [h0, ZMod.val_zero, tent_zero, tent_low m 1 hm]; norm_num
  rw [← hterm]
  exact Finset.single_le_sum (f := fun t : Per n => (tent m t.val - tent m (t + 1).val) ^ 2)
    (fun t _ => sq_nonneg _) (Finset.mem_univ 0)

/-- **The static mode loses its weight with the periodic volume**. -/
theorem static_weight {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) (ε : ℝ)
    (hε : |ε| * (2 * (m : ℝ) ^ 3) ≤ Real.pi) :
    6 / Real.pi ^ 2 * ε ^ 2 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2 ≤
        energy (cartan fun l => ε * (loc3 fun t : Per n => tent m t.val) l) ∧
      bare β (cartan fun l => ε * (loc3 fun t : Per n => tent m t.val) l) ≤
        Real.exp (-(β * (6 / Real.pi ^ 2 * ε ^ 2 * ((n : ℕ) : ℝ) *
          (∑ t : Per n, tent m t.val ^ 2) ^ 2))) := by
  have hpi := Real.pi_pos
  set h := loc3 fun t : Per n => tent m t.val
  have hd1 : ∀ p, d1 (fun l => ε * h l) p = ε * d1 h p := fun p => by
    unfold d1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have hlow : 2 / Real.pi ^ 2 * ε ^ 2 * Q h ≤ energy (cartan fun l => ε * h l) := by
    rw [cartan_energy]
    unfold Q
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [hd1]
    have hb := d1_loc3_bound m p
    have habs : |ε * d1 h p| ≤ Real.pi := by
      rw [abs_mul]
      have : |d1 h p| ≤ 2 * (m : ℝ) ^ 3 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]; exact hb
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg ε)).trans hε
    have := one_sub_cos_ge (ε * d1 h p) habs
    calc 2 / Real.pi ^ 2 * ε ^ 2 * d1 h p ^ 2 = 2 * (ε * d1 h p) ^ 2 / Real.pi ^ 2 := by ring
      _ ≤ _ := this
  have hQ : 3 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2 ≤ Q h := by
    rw [Q_loc]
    have h1 := tent_step_one m hm hn
    have hN : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hS : 0 ≤ (∑ t : Per n, tent m t.val ^ 2) ^ 2 := sq_nonneg _
    calc 3 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2
        = 3 * ((n : ℕ) : ℝ) * 1 * (∑ t : Per n, tent m t.val ^ 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hE : 6 / Real.pi ^ 2 * ε ^ 2 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2 ≤
      energy (cartan fun l => ε * h l) := by
    refine le_trans ?_ hlow
    have : 0 ≤ 2 / Real.pi ^ 2 * ε ^ 2 := by positivity
    calc 6 / Real.pi ^ 2 * ε ^ 2 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2
        = 2 / Real.pi ^ 2 * ε ^ 2 * (3 * ((n : ℕ) : ℝ) * (∑ t : Per n, tent m t.val ^ 2) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ this
  refine ⟨hE, ?_⟩
  unfold bare
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hE hβ])

/-! ### Space-time localized transverse modes -/

/-- `d₁ᵀ ω`. -/
def d1T (ω : Face (Per n) → ℝ) (e : Edge (Site n)) : ℝ := ∑ p, inc p e * ω p

/-- **Exactly transverse**: `⟪d₁ᵀ ω, d₀ λ⟫ = 0`. -/
theorem d1T_transverse (ω : Face (Per n) → ℝ) (lam : Site n → ℝ) :
    ∑ e, d1T ω e * d0 lam e = 0 := by
  unfold d1T
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun p _ => ?_
  have : ∑ e, inc p e * ω p * d0 lam e = ω p * d1 (d0 lam) p := by
    rw [d1_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  rw [this, d1_gauge, mul_zero]

/-- Shifts preserve sums over sites. -/
lemma sum_shift (G : Site n → ℝ) (a : Site n) : ∑ x, G (x + a) = ∑ x, G x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- **General quadratic bound**: `Q(h) ≤ 64 Σ_e h_e²`. -/
theorem Q_le (h : Edge (Site n) → ℝ) : Q h ≤ 64 * ∑ e, h e ^ 2 := by
  classical
  set H : Axis → ℝ := fun μ => ∑ x : Site n, h (x, μ) ^ 2
  have hH0 : ∀ μ, 0 ≤ H μ := fun μ => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hpt : ∀ (x : Site n) (q : PlaqAxes), d1 h (x, q) ^ 2 ≤
      4 * (h (x, q.val.1) ^ 2 + h (x + step q.val.1, q.val.2) ^ 2 +
        h (x + step q.val.2, q.val.1) ^ 2 + h (x, q.val.2) ^ 2) := fun x q => by
    rw [d1_expand]
    nlinarith [sq_nonneg (h (x, q.val.1) - h (x + step q.val.1, q.val.2)),
      sq_nonneg (h (x, q.val.1) + h (x + step q.val.2, q.val.1)),
      sq_nonneg (h (x, q.val.1) + h (x, q.val.2)),
      sq_nonneg (h (x + step q.val.1, q.val.2) + h (x + step q.val.2, q.val.1)),
      sq_nonneg (h (x + step q.val.1, q.val.2) + h (x, q.val.2)),
      sq_nonneg (h (x + step q.val.2, q.val.1) - h (x, q.val.2))]
  have hq : ∀ q : PlaqAxes, ∑ x : Site n, d1 h (x, q) ^ 2 ≤ 8 * (H q.val.1 + H q.val.2) := fun q => by
    calc ∑ x : Site n, d1 h (x, q) ^ 2
        ≤ ∑ x : Site n, 4 * (h (x, q.val.1) ^ 2 + h (x + step q.val.1, q.val.2) ^ 2 +
            h (x + step q.val.2, q.val.1) ^ 2 + h (x, q.val.2) ^ 2) := Finset.sum_le_sum fun x _ => hpt x q
      _ = 8 * (H q.val.1 + H q.val.2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_shift (fun y => h (y, q.val.2) ^ 2), sum_shift (fun y => h (y, q.val.1) ^ 2)]
          simp only [H]; ring
  have hsub : ∑ q : PlaqAxes, (H q.val.1 + H q.val.2) ≤ ∑ p : Axis × Axis, (H p.1 + H p.2) := by
    rw [← Finset.sum_subtype (univ.filter fun p : Axis × Axis => p.1 < p.2) (p := fun p => p.1 < p.2)
      (by simp) (fun p => H p.1 + H p.2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => add_nonneg (hH0 _) (hH0 _)
  have hfull : ∑ p : Axis × Axis, (H p.1 + H p.2) = 8 * ∑ μ, H μ := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]; push_cast; ring
  have htot : ∑ e, h e ^ 2 = ∑ μ, H μ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  unfold Q
  rw [Fintype.sum_prod_type, Finset.sum_comm, htot]
  calc ∑ q : PlaqAxes, ∑ x : Site n, d1 h (x, q) ^ 2 ≤ ∑ q : PlaqAxes, 8 * (H q.val.1 + H q.val.2) :=
        Finset.sum_le_sum fun q _ => hq q
    _ = 8 * ∑ q : PlaqAxes, (H q.val.1 + H q.val.2) := by rw [Finset.mul_sum]
    _ ≤ 8 * (8 * ∑ μ, H μ) := by rw [← hfull]; gcongr
    _ = 64 * ∑ μ, H μ := by ring

/-! ### The discrete curl of a `(0,1)` profile -/

/-- The `(0,1)` face field with profile `W`. -/
def om01 (W : Site n → ℝ) (p : Face (Per n)) : ℝ := if p.2 = ax01 then W p.1 else 0

lemma inc_ax01_one (y x : Site n) :
    inc ((y, ax01) : Face (Per n)) ((x, 1) : Edge (Site n)) =
      (if y + step 0 = x then 1 else 0) - (if y = x then 1 else 0) := by
  obtain ⟨f0, f1, f2, f3⟩ := flink_vals ((y, ax01) : Face (Per n))
  unfold inc sgn
  rw [Fin.sum_univ_four, f0, f1, f2, f3]
  simp [fsteps, posDir, negDir, ax01, Prod.ext_iff]
  split_ifs <;> ring

lemma inc_ax01_other (y x : Site n) (μ : Axis) (h0 : μ ≠ 0) (h1 : μ ≠ 1) :
    inc ((y, ax01) : Face (Per n)) ((x, μ) : Edge (Site n)) = 0 := by
  obtain ⟨f0, f1, f2, f3⟩ := flink_vals ((y, ax01) : Face (Per n))
  unfold inc
  rw [Fin.sum_univ_four, f0, f1, f2, f3]
  simp [ax01, Prod.ext_iff, Ne.symm h0, Ne.symm h1]

lemma d1T_om01_reduce (W : Site n → ℝ) (e : Edge (Site n)) :
    d1T (om01 W) e = ∑ y : Site n, inc ((y, ax01) : Face (Per n)) e * W y := by
  unfold d1T
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => sum_axes _ _ fun a => ?_
  unfold om01
  split_ifs with h
  · subst h; rfl
  · simp

/-- **The curl values**. -/
theorem curl_vals (W : Site n → ℝ) (x : Site n) :
    d1T (om01 W) (x, 0) = W x - W (x - step 1) ∧
      d1T (om01 W) (x, 1) = W (x - step 0) - W x ∧
      d1T (om01 W) (x, 2) = 0 ∧ d1T (om01 W) (x, 3) = 0 := by
  classical
  have e1 : ∀ y : Site n, (y + step 1 = x) ↔ (y = x - step 1) := fun y => eq_sub_iff_add_eq.symm
  have e0 : ∀ y : Site n, (y + step 0 = x) ↔ (y = x - step 0) := fun y => eq_sub_iff_add_eq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d1T_om01_reduce]
    simp_rw [inc_ax01, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, e1]
    simp
  · rw [d1T_om01_reduce]
    simp_rw [inc_ax01_one, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, e0]
    simp
  · rw [d1T_om01_reduce]
    have hz : ∀ y : Site n, inc ((y, ax01) : Face (Per n)) ((x, 2) : Edge (Site n)) = 0 :=
      fun y => inc_ax01_other y x 2 (by decide) (by decide)
    simp [hz]
  · rw [d1T_om01_reduce]
    have hz : ∀ y : Site n, inc ((y, ax01) : Face (Per n)) ((x, 3) : Edge (Site n)) = 0 :=
      fun y => inc_ax01_other y x 3 (by decide) (by decide)
    simp [hz]

/-- The four-fold tent profile. -/
def W4 (f : Per n → ℝ) (x : Site n) : ℝ := f (x 0) * f (x 1) * f (x 2) * f (x 3)

lemma back_sum (f : Per n → ℝ) : ∑ t : Per n, (f t - f (t - 1)) ^ 2 = ∑ t, (f t - f (t + 1)) ^ 2 := by
  have h := Fintype.sum_equiv (Equiv.addRight (1 : Per n)) (fun t => (f (t + 1) - f t) ^ 2)
    (fun s => (f s - f (s - 1)) ^ 2) (fun t => by simp)
  rw [← h]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- **n-free norm of the curl mode**: `Σ_e h_e² = 2 Δ S³`. -/
theorem curl_norm (f : Per n → ℝ) :
    ∑ e, d1T (om01 (W4 f)) e ^ 2 =
      2 * (∑ t, (f t - f (t + 1)) ^ 2) * (∑ t, f t ^ 2) ^ 3 := by
  rw [Fintype.sum_prod_type]
  have hx : ∀ x : Site n, ∑ μ : Axis, d1T (om01 (W4 f)) (x, μ) ^ 2 =
      f (x 0) ^ 2 * (f (x 1) - f (x 1 - 1)) ^ 2 * f (x 2) ^ 2 * f (x 3) ^ 2 +
      (f (x 0 - 1) - f (x 0)) ^ 2 * f (x 1) ^ 2 * f (x 2) ^ 2 * f (x 3) ^ 2 := fun x => by
    obtain ⟨h0, h1, h2, h3⟩ := curl_vals (W4 f) x
    rw [Fin.sum_univ_four]
    try simp only [Fin.isValue] at h0 h1 h2 h3 ⊢
    rw [h0, h1, h2, h3]
    simp [W4, step_apply]; ring
  simp_rw [hx]
  rw [Finset.sum_add_distrib,
    sum4 (fun t => f t ^ 2) (fun t => (f t - f (t - 1)) ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2),
    sum4 (fun t => (f (t - 1) - f t) ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2),
    back_sum]
  have : ∑ t : Per n, (f (t - 1) - f t) ^ 2 = ∑ t, (f t - f (t + 1)) ^ 2 := by
    rw [← back_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [this]; ring

/-- **Finite, volume-independent action of the space-time localized mode**. -/
theorem curl_energy (f : Per n → ℝ) (ε : ℝ) :
    energy (cartan fun l => ε * d1T (om01 (W4 f)) l) ≤
      64 * ε ^ 2 * (∑ t, (f t - f (t + 1)) ^ 2) * (∑ t, f t ^ 2) ^ 3 := by
  refine (cartan_le_quad _).trans ?_
  rw [Q_smul]
  have := Q_le (d1T (om01 (W4 f)))
  rw [curl_norm] at this
  have he := sq_nonneg ε
  nlinarith [mul_le_mul_of_nonneg_left this he]

end

end Foundations.Substitutions.WilsonTick.Orient
