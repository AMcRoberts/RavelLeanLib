import Foundations.Substitutions.WilsonTick.Update

/-! The surviving obstruction: a localized, static, one-color mode.

`FluxSector` shows that uniform flux carries no weight when `n → ∞` is taken first. What survives is
local in space. On the actual periodic lattice take the one-color field in direction `0`
`h(x, 0) = f(x₁) f(x₂) f(x₃)` (static in `x₀`), `f` the tent of width `2m`.

* `Q_loc`: `Q(h) = 3 n Δ S²` and `norm_loc`: `Σ_e h_e² = n S³`, with `Δ = Σ_t (f t - f(t+1))²`,
  `S = Σ_t f(t)²` (the factor `n` is the static direction).
* `loc_transverse`: `h ⊥ d₀ λ` for every `λ` (gauge quotient).
* `loc_ratio`: for the tent, `Q(h) ≤ (18 / m²) Σ_e h_e²`; with `Linear`/`SlowMode.jacobi_defect`
  (`D_e ≠ 0` from `Jacobi.D_ne`) the D-weighted Jacobi defect of the signed center map is
  `Σ_e D_e h_e (h_e - center(h)_e) = Q(h) ≤ (18/m²) ‖h‖²`.
* `loc_support`: `h` vanishes outside the spatial block `x₁, x₂, x₃ ∈ [0, 2m]` (common exterior).
* `tent_S`: `S = Σ_{k ≤ 2m} tent(k)²` does not depend on `n`; `loc_slice_energy`: the actual Wilson
  action of the SU(2) configuration `cartan (ε h)` per static slice is
  `energy / n ≤ 3 ε² m S²`, independent of the volume, with zero commutator term (`Cartan`).

So this mode survives the volume-first limit with finite action per slice; its signed Jacobi defect
is `O(m⁻²)`, and at fixed physical block size under refinement (`m = L/a → ∞`) it vanishes. This is
the exact term that a fixed-physical-time estimate must control, and on it the classical Wilson
action provides no nonabelian term.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The `(0,2)` and `(0,3)` planes. -/
def ax02 : PlaqAxes := ⟨(0, 2), by decide⟩
def ax03 : PlaqAxes := ⟨(0, 3), by decide⟩

/-- The localized static field. -/
def loc3 (f : Per n → ℝ) (l : Edge (Site n)) : ℝ :=
  if l.2 = 0 then f (l.1 1) * f (l.1 2) * f (l.1 3) else 0

/-- Its profile. -/
def F3 (f : Per n → ℝ) (x : Site n) : ℝ := f (x 1) * f (x 2) * f (x 3)

lemma d1_loc3_sq (f : Per n → ℝ) (x : Site n) (q : PlaqAxes) :
    d1 (loc3 f) (x, q) ^ 2 =
      (if q = ax01 then (F3 f x - F3 f (x + step 1)) ^ 2 else 0) +
      (if q = ax02 then (F3 f x - F3 f (x + step 2)) ^ 2 else 0) +
      (if q = ax03 then (F3 f x - F3 f (x + step 3)) ^ 2 else 0) := by
  rw [d1_expand]
  obtain ⟨⟨a, b⟩, hab⟩ := q
  simp only at hab ⊢
  fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;>
    simp [loc3, F3, ax01, ax02, ax03, step_apply] <;> ring

/-- Product sums over the four coordinates. -/
lemma sum4 (g0 g1 g2 g3 : Per n → ℝ) :
    ∑ x : Site n, g0 (x 0) * g1 (x 1) * g2 (x 2) * g3 (x 3) =
      (∑ t, g0 t) * (∑ t, g1 t) * (∑ t, g2 t) * (∑ t, g3 t) := by
  have h := Finset.prod_univ_sum (fun _ : Axis => (univ : Finset (Per n))) ![g0, g1, g2, g3]
  rw [Fintype.piFinset_univ] at h
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
  exact h.symm

lemma sum_one : ∑ _t : Per n, (1 : ℝ) = (n : ℕ) := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]; simp

/-- **The quadratic action of the localized mode**. -/
theorem Q_loc (f : Per n → ℝ) :
    Q (loc3 f) = 3 * ((n : ℕ) : ℝ) * (∑ t, (f t - f (t + 1)) ^ 2) * (∑ t, f t ^ 2) ^ 2 := by
  unfold Q
  rw [Fintype.sum_prod_type]
  simp_rw [d1_loc3_sq]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e1 : ∀ x : Site n, (F3 f x - F3 f (x + step 1)) ^ 2 =
      1 * (f (x 1) - f (x 1 + 1)) ^ 2 * f (x 2) ^ 2 * f (x 3) ^ 2 := fun x => by
    simp [F3, step_apply]; ring
  have e2 : ∀ x : Site n, (F3 f x - F3 f (x + step 2)) ^ 2 =
      1 * f (x 1) ^ 2 * (f (x 2) - f (x 2 + 1)) ^ 2 * f (x 3) ^ 2 := fun x => by
    simp [F3, step_apply]; ring
  have e3 : ∀ x : Site n, (F3 f x - F3 f (x + step 3)) ^ 2 =
      1 * f (x 1) ^ 2 * f (x 2) ^ 2 * (f (x 3) - f (x 3 + 1)) ^ 2 := fun x => by
    simp [F3, step_apply]; ring
  simp_rw [e1, e2, e3]
  rw [sum4 (fun _ => 1) (fun t => (f t - f (t + 1)) ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2),
    sum4 (fun _ => 1) (fun t => f t ^ 2) (fun t => (f t - f (t + 1)) ^ 2) (fun t => f t ^ 2),
    sum4 (fun _ => 1) (fun t => f t ^ 2) (fun t => f t ^ 2) (fun t => (f t - f (t + 1)) ^ 2),
    sum_one]
  ring

theorem norm_loc (f : Per n → ℝ) :
    ∑ l, loc3 f l ^ 2 = ((n : ℕ) : ℝ) * (∑ t, f t ^ 2) ^ 3 := by
  rw [Fintype.sum_prod_type]
  have e : ∀ x : Site n, ∑ μ : Axis, loc3 f (x, μ) ^ 2 =
      1 * f (x 1) ^ 2 * f (x 2) ^ 2 * f (x 3) ^ 2 := fun x => by
    simp [loc3]; ring
  simp_rw [e]
  rw [sum4 (fun _ => 1) (fun t => f t ^ 2) (fun t => f t ^ 2) (fun t => f t ^ 2), sum_one]
  ring

/-- **Gauge quotient**: the localized mode is orthogonal to every gauge direction. -/
theorem loc_transverse (f : Per n → ℝ) (lam : Site n → ℝ) : ∑ l, loc3 f l * d0 lam l = 0 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Site n, ∑ μ : Axis, loc3 f (x, μ) * d0 lam (x, μ) =
      F3 f x * lam (x + step 0) - F3 f x * lam x := fun x => by
    simp [loc3, F3, d0]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addRight (step 0)) _ _ fun x => ?_
  simp [F3, step_apply]

/-! ### The tent -/

lemma tent_diff (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2 ≤ 2 * m := by
  have : Fact (1 < (n : ℕ)) := ⟨by omega⟩
  have hval : ∀ t : Per n, (t + 1).val = (t.val + 1) % (n : ℕ) := fun t => by
    rw [ZMod.val_add, ZMod.val_one]
  simp_rw [hval]
  rw [sum_zmod (fun k => (tent m k - tent m ((k + 1) % (n : ℕ))) ^ 2)]
  calc ∑ k ∈ range (n : ℕ), (tent m k - tent m ((k + 1) % (n : ℕ))) ^ 2
      ≤ ∑ k ∈ range (n : ℕ), (if k < 2 * m then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        split_ifs with h2
        · have hmod : (k + 1) % (n : ℕ) = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have := tent_lip m k
          rw [abs_sub_comm] at this
          have h0 := abs_nonneg (tent m k - tent m (k + 1))
          nlinarith [sq_abs (tent m k - tent m (k + 1))]
        · push Not at h2
          rw [tent_zero_of m k h2]
          rcases Nat.lt_or_ge (k + 1) (n : ℕ) with h3 | h3
          · rw [Nat.mod_eq_of_lt h3, tent_zero_of m (k + 1) (by omega)]; simp
          · have : (k + 1) % (n : ℕ) = 0 := by
              rw [show k + 1 = (n : ℕ) by omega, Nat.mod_self]
            rw [this, tent_zero]; simp
    _ = 2 * m := by
        rw [Finset.sum_boole]
        have : (range (n : ℕ)).filter (· < 2 * m) = range (2 * m) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [this, Finset.card_range]; push_cast; ring

/-- The tent mass does not depend on the volume. -/
lemma tent_S (m : ℕ) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    ∑ t : Per n, tent m t.val ^ 2 = ∑ k ∈ range (2 * m + 1), tent m k ^ 2 := by
  rw [sum_zmod (fun k => tent m k ^ 2)]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hn) fun k hk hk' => ?_).symm
  rw [Finset.mem_range] at hk'
  rw [tent_zero_of m k (by omega)]; simp

lemma tent_mass (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    (m : ℝ) ^ 3 / 3 ≤ ∑ t : Per n, tent m t.val ^ 2 := by
  rw [sum_zmod (fun k => tent m k ^ 2)]
  have hsub : range (m + 1) ⊆ range (n : ℕ) := Finset.range_subset_range.mpr (by omega)
  calc (m : ℝ) ^ 3 / 3 ≤ ∑ k ∈ range (m + 1), (k : ℝ) ^ 2 := by
        have := sum_sq_range (m + 1)
        push_cast at this
        have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [sq_nonneg (m : ℝ)]
    _ = ∑ k ∈ range (m + 1), tent m k ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [tent_low m k (by simp at hk; omega)]
    _ ≤ ∑ k ∈ range (n : ℕ), tent m k ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- **Localized Rayleigh ratio**: `Q(h) ≤ (18 / m²) Σ_e h_e²` for the tent mode. -/
theorem loc_ratio (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    Q (loc3 fun t : Per n => tent m t.val) ≤
      18 / (m : ℝ) ^ 2 * ∑ l, (loc3 fun t : Per n => tent m t.val) l ^ 2 := by
  rw [Q_loc, norm_loc]
  set Δ := ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2
  set S := ∑ t : Per n, tent m t.val ^ 2
  have hΔ : Δ ≤ 2 * m := tent_diff m hm hn
  have hS : (m : ℝ) ^ 3 / 3 ≤ S := tent_mass m hm hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun t _ => sq_nonneg _
  have key : Δ ≤ 6 / (m : ℝ) ^ 2 * S := by
    have : 2 * (m : ℝ) = 6 / (m : ℝ) ^ 2 * ((m : ℝ) ^ 3 / 3) := by field_simp; ring
    calc Δ ≤ 2 * m := hΔ
      _ = _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by positivity)
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  calc 3 * ((n : ℕ) : ℝ) * Δ * S ^ 2 ≤ 3 * ((n : ℕ) : ℝ) * (6 / (m : ℝ) ^ 2 * S) * S ^ 2 := by
        gcongr
    _ = 18 / (m : ℝ) ^ 2 * (((n : ℕ) : ℝ) * S ^ 3) := by ring

/-- **Signed Jacobi defect of the localized mode**. -/
theorem loc_defect (hn2 : 2 ≤ (n : ℕ)) (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    ∑ e : Edge (Site n), D e * (loc3 fun t : Per n => tent m t.val) e *
        ((loc3 fun t : Per n => tent m t.val) e - center (loc3 fun t : Per n => tent m t.val) e) ≤
      18 / (m : ℝ) ^ 2 * ∑ l, (loc3 fun t : Per n => tent m t.val) l ^ 2 := by
  rw [jacobi_defect _ (D_ne hn2)]
  exact loc_ratio m hm hn

/-- Support in the spatial block. -/
lemma loc_support (m : ℕ) (l : Edge (Site n))
    (hl : 2 * m ≤ (l.1 1).val ∨ 2 * m ≤ (l.1 2).val ∨ 2 * m ≤ (l.1 3).val) :
    (loc3 fun t : Per n => tent m t.val) l = 0 := by
  unfold loc3; split_ifs
  · rcases hl with h | h | h <;> simp [tent_zero_of m _ h]
  · rfl

/-- **Volume-independent action per static slice** of the actual SU(2) configuration. -/
theorem loc_slice_energy (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) (ε : ℝ) :
    energy (cartan fun l => ε * (loc3 fun t : Per n => tent m t.val) l) / ((n : ℕ) : ℝ) ≤
      3 * ε ^ 2 * m * (∑ k ∈ range (2 * m + 1), tent m k ^ 2) ^ 2 := by
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rw [div_le_iff₀ hN]
  refine (cartan_le_quad _).trans ?_
  rw [Q_smul, Q_loc, tent_S m hn]
  have hΔ := tent_diff m hm hn
  set S := ∑ k ∈ range (2 * m + 1), tent m k ^ 2
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
  have he : 0 ≤ ε ^ 2 := sq_nonneg ε
  calc ε ^ 2 * (3 * ((n : ℕ) : ℝ) * (∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2) * S ^ 2) / 2
      ≤ ε ^ 2 * (3 * ((n : ℕ) : ℝ) * (2 * m) * S ^ 2) / 2 := by gcongr
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
