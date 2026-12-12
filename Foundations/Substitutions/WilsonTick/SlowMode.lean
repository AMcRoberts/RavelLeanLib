import Foundations.Substitutions.WilsonTick.Cartan

/-! The obstruction: slowly varying transverse modes on a block with common exterior.

On the actual periodic lattice take the one-color field `h(x, μ) = f(x₁)` for `μ = 0` and `0`
otherwise (a link field pointing along axis `0`, varying only along axis `1`).

* `d1_slow`: its oriented coboundary is `f(x₁) - f(x₁ + 1)` on the `(0,1)` faces and `0` elsewhere.
* `transverse`: `⟪h, d₀ λ⟫ = 0` for every `λ`: `h` lies in the gauge quotient (it is not a gauge
  direction).
* `jacobi_defect`: `Σ_e D_e h_e (h_e - center(h)_e) = Q(h)`: the (D-weighted) contraction defect of
  the signed Jacobi center map of `Signed`/`Linear` is exactly the quadratic action.
* `tent_ratio`: for the tent profile of width `2m` (`f = 0` outside a block of `2m + 1` slices, so
  `h` vanishes on the common exterior), `Q(h) ≤ (6 / m²) Σ_e h_e²`.

So the linear part of the center mismatch map contracts these modes only by `1 - O(ℓ⁻²)` on a
block of side `ℓ = 2m` lattice units. At fixed physical block size and running coupling
(`ℓ = ℓ_phys / a → ∞`) this defect vanishes; in addition, by `Cartan`, on such one-color fields the
actual action is the compact U(1) action, `≤ Q/2`, with zero commutator term. This is the exact
term that prevents a fixed-physical-time estimate from the classical action: the gain has to come
from the off-Cartan (nonabelian) directions of the conditional Wilson integral, not from the action
restricted to these modes.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-- The slow field. -/
def slow (f : Per n → ℝ) (l : Edge (Site n)) : ℝ := if l.2 = 0 then f (l.1 1) else 0

/-- The `(0,1)` plane. -/
def ax01 : PlaqAxes := ⟨(0, 1), by decide⟩

lemma d1_expand (A : Edge (Site n) → ℝ) (p : Face (Per n)) :
    d1 A p = A (p.1, p.2.val.1) + A (p.1 + step p.2.val.1, p.2.val.2) -
      A (p.1 + step p.2.val.2, p.2.val.1) - A (p.1, p.2.val.2) := by
  obtain ⟨h0, h1, h2, h3⟩ := flink_vals p
  unfold d1 sgn
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp [fsteps, posDir, negDir]; ring

lemma d1_slow (f : Per n → ℝ) (p : Face (Per n)) :
    d1 (slow f) p = if p.2 = ax01 then f (p.1 1) - f (p.1 1 + 1) else 0 := by
  rw [d1_expand]
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  simp only at hab ⊢
  fin_cases a <;> fin_cases b <;> (try (exfalso; revert hab; decide)) <;>
    simp_all [slow, ax01, step_apply] <;> ring

lemma sum_axes (g : PlaqAxes → ℝ) (c : ℝ) (h : ∀ q, g q = if q = ax01 then c else 0) :
    ∑ q, g q = c := by
  simp_rw [h]; simp

/-- **The quadratic action of the slow field**. -/
theorem Q_slow (f : Per n → ℝ) : Q (slow f) = ∑ x : Site n, (f (x 1) - f (x 1 + 1)) ^ 2 := by
  unfold Q
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine sum_axes _ _ fun q => ?_
  rw [d1_slow]; split_ifs <;> simp

theorem norm_slow (f : Per n → ℝ) : ∑ l, slow f l ^ 2 = ∑ x : Site n, f (x 1) ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [slow]

/-- **Transverse**: the slow field is orthogonal to every gauge direction. -/
theorem transverse (f : Per n → ℝ) (lam : Site n → ℝ) : ∑ l, slow f l * d0 lam l = 0 := by
  rw [Fintype.sum_prod_type]
  have h : ∀ x : Site n, ∑ μ : Axis, slow f (x, μ) * d0 lam (x, μ) =
      f (x 1) * lam (x + step 0) - f (x 1) * lam x := fun x => by
    simp [slow, d0]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addRight (step 0)) _ _ fun x => ?_
  simp [step_apply]

/-- **Jacobi defect = quadratic action**: `Σ_e D_e h_e (h_e - center(h)_e) = Q(h)`. -/
theorem jacobi_defect (h : Edge (Site n) → ℝ) (hD : ∀ e : Edge (Site n), D e ≠ 0) :
    ∑ e : Edge (Site n), D e * h e * (h e - center h e) = Q h := by
  have hc := cross_term h h
  unfold Q
  rw [show ∑ p, d1 h p ^ 2 = ∑ p, d1 h p * d1 h p from Finset.sum_congr rfl fun p _ => pow_two _, hc]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold center
  field_simp [hD e]
  ring

/-! ### The tent profile -/

/-- Sums over `ZMod n` as sums over `range n`. -/
lemma sum_zmod (F : ℕ → ℝ) : ∑ t : Per n, F t.val = ∑ k ∈ range (n : ℕ), F k := by
  have hinj : Set.InjOn (fun t : Per n => t.val) (univ : Finset (Per n)) :=
    fun a _ b _ h => ZMod.val_injective _ h
  rw [← Finset.sum_image hinj]
  congr 1
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨t, rfl⟩; exact ZMod.val_lt t
  · intro hk; exact ⟨(k : ZMod (n : ℕ)), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]⟩

/-- Fibers of `x ↦ x₁` have the same size. -/
lemma fiber_sum (G : Per n → ℝ) :
    ∑ x : Site n, G (x 1) = (Fintype.card ({j : Axis // j ≠ 1} → Per n) : ℝ) * ∑ t, G t := by
  rw [← Fintype.sum_equiv (Equiv.piSplitAt (1 : Axis) fun _ => Per n).symm
    (fun q => G q.1) (fun x => G (x 1)) (fun q => by simp [Equiv.piSplitAt])]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.mul_sum]

/-- The tent of width `2m`. -/
def tent (m : ℕ) (k : ℕ) : ℝ := max 0 (min (k : ℝ) (2 * m - k))

lemma tent_lip (m k : ℕ) : |tent m (k + 1) - tent m k| ≤ 1 := by
  unfold tent
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (by norm_num) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · push_cast; rw [show (k : ℝ) + 1 - k = 1 by ring]; simp
  · push_cast; rw [show 2 * (m : ℝ) - (k + 1) - (2 * m - k) = -1 by ring]; simp

lemma tent_zero_of (m k : ℕ) (hk : 2 * m ≤ k) : tent m k = 0 := by
  unfold tent
  have : (2 * (m : ℝ) - k) ≤ 0 := by
    have : (2 * m : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [max_eq_left (le_trans (min_le_right _ _) this)]

lemma tent_zero (m : ℕ) : tent m 0 = 0 := by unfold tent; simp

lemma tent_low (m k : ℕ) (hk : k ≤ m) : tent m k = k := by
  unfold tent
  have : (k : ℝ) ≤ 2 * m - k := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    linarith
  rw [min_eq_left this, max_eq_right (Nat.cast_nonneg k)]

lemma sum_sq_range (M : ℕ) : 6 * ∑ k ∈ range M, (k : ℝ) ^ 2 = (M - 1 : ℝ) * M * (2 * M - 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Tent ratio**: for `m ≥ 1` and `2m + 1 ≤ n`, the slow field of the tent profile satisfies
`Q(h) ≤ (6 / m²) Σ_e h_e²`, and it vanishes on slices `x₁ ∉ [0, 2m]`. -/
theorem tent_ratio (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) :
    Q (slow fun t : Per n => tent m t.val) ≤
      6 / (m : ℝ) ^ 2 * ∑ l, (slow fun t : Per n => tent m t.val) l ^ 2 := by
  have hN : 2 ≤ (n : ℕ) := by omega
  have : Fact (1 < (n : ℕ)) := ⟨by omega⟩
  have f1 := fiber_sum (fun t : Per n => (tent m t.val - tent m (t + 1).val) ^ 2)
  have f2 := fiber_sum (fun t : Per n => tent m t.val ^ 2)
  rw [Q_slow, norm_slow, f1, f2]
  set N := (Fintype.card ({j : Axis // j ≠ 1} → Per n) : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the difference sum
  have hval : ∀ t : Per n, (t + 1).val = (t.val + 1) % (n : ℕ) := fun t => by
    rw [ZMod.val_add, ZMod.val_one]
  have hdiff : ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2 ≤ 2 * m := by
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
  -- the mass sum
  have hmass : (m : ℝ) ^ 3 / 3 ≤ ∑ t : Per n, tent m t.val ^ 2 := by
    rw [sum_zmod (fun k => tent m k ^ 2)]
    have hsub : range (m + 1) ⊆ range (n : ℕ) := Finset.range_subset_range.mpr (by omega)
    calc (m : ℝ) ^ 3 / 3 ≤ ∑ k ∈ range (m + 1), (k : ℝ) ^ 2 := by
          have := sum_sq_range (m + 1)
          push_cast at this
          have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
          nlinarith [sq_nonneg (m : ℝ)]
      _ = ∑ k ∈ range (m + 1), tent m k ^ 2 :=
          Finset.sum_congr rfl fun k hk => by
            rw [tent_low m k (by simp at hk; omega)]
      _ ≤ ∑ k ∈ range (n : ℕ), tent m k ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2 ≤
      6 / (m : ℝ) ^ 2 * ∑ t : Per n, tent m t.val ^ 2 := by
    have : 2 * (m : ℝ) = 6 / (m : ℝ) ^ 2 * ((m : ℝ) ^ 3 / 3) := by field_simp; ring
    calc _ ≤ 2 * (m : ℝ) := hdiff
      _ = _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  calc N * ∑ t : Per n, (tent m t.val - tent m (t + 1).val) ^ 2
      ≤ N * (6 / (m : ℝ) ^ 2 * ∑ t : Per n, tent m t.val ^ 2) := mul_le_mul_of_nonneg_left key hN0
    _ = _ := by ring

/-- The tent field vanishes outside the block of slices `x₁ ∈ [0, 2m]`. -/
lemma tent_support (m : ℕ) (l : Edge (Site n)) (hl : 2 * m ≤ (l.1 1).val) :
    (slow fun t : Per n => tent m t.val) l = 0 := by
  unfold slow; split_ifs
  · exact tent_zero_of m _ hl
  · rfl

lemma Q_smul (ε : ℝ) (h : Edge (Site n) → ℝ) : Q (fun l => ε * h l) = ε ^ 2 * Q h := by
  unfold Q d1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show ∑ k, sgn p k * (ε * h (flink p k)) = ε * ∑ k, sgn p k * h (flink p k) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
  ring

/-- **Actual Wilson action of the slow Cartan mode**: the SU(2) configuration with angles `ε h`
(`h` the tent field of width `2m`) has `energy ≤ (3 ε² / m²) Σ_e h_e²`, with zero commutator
term. -/
theorem slow_cartan (m : ℕ) (hm : 1 ≤ m) (hn : 2 * m + 1 ≤ (n : ℕ)) (ε : ℝ) :
    energy (cartan fun l => ε * (slow fun t : Per n => tent m t.val) l) ≤
      3 * ε ^ 2 / (m : ℝ) ^ 2 * ∑ l, (slow fun t : Per n => tent m t.val) l ^ 2 := by
  refine (cartan_le_quad _).trans ?_
  rw [Q_smul]
  have := tent_ratio (n := n) m hm hn
  have hε := sq_nonneg ε
  calc ε ^ 2 * Q (slow fun t : Per n => tent m t.val) / 2
      ≤ ε ^ 2 * (6 / (m : ℝ) ^ 2 * ∑ l, (slow fun t : Per n => tent m t.val) l ^ 2) / 2 := by
        gcongr
    _ = _ := by ring

end

end Foundations.Substitutions.WilsonTick.Orient
