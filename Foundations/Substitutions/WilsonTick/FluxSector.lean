import Foundations.Substitutions.WilsonTick.Flux

/-! The constant-flux obstruction under the periodic normalization and the order of limits.

`Flux.ramp_center` shows that a constant Cartan flux is an exact fixed point of the staple-center
map. Here its weight under the actual periodic Wilson action is computed.

* `ramp_energy`: on the periodic torus of side `n`,
  `energy (cartan (ramp ε)) = n³ ((n - 1)(1 - cos ε) + (1 - cos (ε (n - 1))))`: the uniform flux
  must return through the seam.
* `flux_quantized`: if `ε n = 2π k` (`k ∈ ℤ`) the seam face carries the same angle and
  `energy = n⁴ (1 - cos ε)`: the periodic constant-flux sectors are quantized.
* `one_sub_cos_ge`: `1 - cos x ≥ 2 x² / π²` for `|x| ≤ π`.
* `flux_weight`: for `ε = 2πk/n`, `|ε| ≤ π`: `energy ≥ 8 k² n²` and
  `bare β (cartan (ramp ε)) ≤ exp (-8 β k² n²)`. So the uniform-flux sectors carry no weight in the
  infinite-volume limit taken first at any fixed `β > 0`: the `k = 0`-transverse-momentum obstruction
  does not survive the required order of limits as a weighted contribution.
* `column_energy`: per transverse column (periodic normalization by `n³`) the quantized flux costs
  `n (1 - cos(2πk/n)) ≤ 2π² k² / n`, which tends to `0`: the comparison that survives is per unit
  transverse area, at nonzero transverse momentum, not the global uniform flux.
* `ramp_polyakov`: the straight line of `m` steps in direction `0` reads `e^{i m ε x₁}`;
  `flux_polyakov_trivial`: in a quantized sector (`m = n`, `εn = 2πk`) every such Polyakov line is the
  identity: the flux sector is visible in plaquettes (gauge-invariant), not as a selected holonomy
  phase.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

variable {n : Side}

lemma fiber_card :
    (Fintype.card ({j : Axis // j ≠ 1} → Per n) : ℝ) = ((n : ℕ) : ℝ) ^ 3 := by
  rw [Fintype.card_fun, ZMod.card]
  have : Fintype.card {j : Axis // j ≠ 1} = 3 := by decide
  rw [this]; push_cast; ring

/-- **Exact periodic energy of the constant-flux configuration**. -/
theorem ramp_energy (ε : ℝ) :
    energy (cartan (ramp (n := n) ε)) = ((n : ℕ) : ℝ) ^ 3 *
      ((((n : ℕ) : ℝ) - 1) * (1 - Real.cos ε) + (1 - Real.cos (ε * (((n : ℕ) : ℝ) - 1)))) := by
  rw [cartan_energy, Fintype.sum_prod_type]
  have hin : ∀ x : Site n, ∑ a : PlaqAxes, (1 - Real.cos (d1 (ramp ε) (x, a))) =
      1 - Real.cos (rampf ε (x 1) - rampf ε (x 1 + 1)) := fun x =>
    sum_axes _ _ fun a => by
      unfold ramp; rw [d1_slow]
      split_ifs <;> simp
  simp_rw [hin]
  have hf := fiber_sum (n := n) (fun t => 1 - Real.cos (rampf ε t - rampf ε (t + 1)))
  rw [hf, fiber_card]
  congr 1
  -- the one-dimensional sum
  obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  have hval : ∀ t : Per n, (t + 1).val = (t.val + 1) % (n : ℕ) := fun t => by
    rcases Nat.lt_or_ge 1 (n : ℕ) with h | h
    · haveI : Fact (1 < (n : ℕ)) := ⟨h⟩
      rw [ZMod.val_add, ZMod.val_one]
    · have h1 : (n : ℕ) = 1 := by have := n.pos; omega
      have : ∀ s : Per n, s.val = 0 := fun s => by have := ZMod.val_lt s; omega
      rw [this, this, h1]
  have e1 : ∀ t : Per n, 1 - Real.cos (rampf ε t - rampf ε (t + 1)) =
      (fun k : ℕ => 1 - Real.cos (ε * ((k : ℝ) - (((k + 1) % (n : ℕ) : ℕ) : ℝ)))) t.val := fun t => by
    simp only [rampf, hval]; congr 2; ring
  simp_rw [e1]
  rw [sum_zmod (fun k : ℕ => 1 - Real.cos (ε * ((k : ℝ) - (((k + 1) % (n : ℕ) : ℕ) : ℝ)))), hm,
    Finset.sum_range_succ]
  have hlast : (m + 1) % (m + 1) = 0 := Nat.mod_self _
  rw [hlast]
  have hbody : ∀ k ∈ range m, 1 - Real.cos (ε * ((k : ℝ) - (((k + 1) % (m + 1) : ℕ) : ℝ))) =
      1 - Real.cos ε := fun k hk => by
    rw [Finset.mem_range] at hk
    rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    rw [show ε * ((k : ℝ) - (k + 1)) = -ε by ring, Real.cos_neg]
  rw [Finset.sum_congr rfl hbody, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring_nf

/-- **Flux quantization** on the periodic torus. -/
theorem flux_quantized (ε : ℝ) (k : ℤ) (hk : ε * ((n : ℕ) : ℝ) = 2 * Real.pi * k) :
    energy (cartan (ramp (n := n) ε)) = ((n : ℕ) : ℝ) ^ 4 * (1 - Real.cos ε) := by
  rw [ramp_energy]
  have hc : Real.cos (ε * (((n : ℕ) : ℝ) - 1)) = Real.cos ε := by
    rw [show ε * (((n : ℕ) : ℝ) - 1) = (k : ℝ) * (2 * Real.pi) - ε by linarith [hk],
      Real.cos_sub, Real.cos_int_mul_two_pi, Real.sin_periodic.int_mul_eq k, Real.sin_zero]
    ring
  rw [hc]; ring

/-- `1 - cos x ≥ 2 x² / π²` for `|x| ≤ π`. -/
lemma one_sub_cos_ge (x : ℝ) (hx : |x| ≤ Real.pi) : 2 * x ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
  have hpi := Real.pi_pos
  have h2 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have := Real.cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    have h3 := Real.sin_sq_add_cos_sq (x / 2)
    nlinarith
  have hy : |x / 2| ≤ Real.pi / 2 := by rw [abs_div]; norm_num; linarith
  have hj : 2 / Real.pi * |x / 2| ≤ |Real.sin (x / 2)| := by
    rcases le_total 0 (x / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by
        rw [abs_of_nonneg h] at hy; linarith))]
      exact Real.mul_le_sin h (by rw [abs_of_nonneg h] at hy; exact hy)
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by
        rw [abs_of_nonpos h] at hy; linarith))]
      have := Real.mul_le_sin (x := -(x / 2)) (by linarith) (by rw [abs_of_nonpos h] at hy; linarith)
      rw [Real.sin_neg] at this; linarith
  have hsq : (2 / Real.pi * |x / 2|) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (x / 2))]
    exact pow_le_pow_left₀ (by positivity) hj 2
  rw [mul_pow, sq_abs, div_pow] at hsq
  rw [h2]
  have : 2 * x ^ 2 / Real.pi ^ 2 = 2 * (2 ^ 2 / Real.pi ^ 2 * (x / 2) ^ 2) := by
    field_simp
    try ring
  rw [this]; linarith

/-- **Weight of a quantized flux sector**: `energy ≥ 8 k² n²`, so
`bare β (cartan (ramp ε)) ≤ exp (-8 β k² n²)`. -/
theorem flux_weight {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) (k : ℤ)
    (hk : ε * ((n : ℕ) : ℝ) = 2 * Real.pi * k) (hε : |ε| ≤ Real.pi) :
    8 * (k : ℝ) ^ 2 * ((n : ℕ) : ℝ) ^ 2 ≤ energy (cartan (ramp (n := n) ε)) ∧
      bare β (cartan (ramp (n := n) ε)) ≤ Real.exp (-(8 * β * (k : ℝ) ^ 2 * ((n : ℕ) : ℝ) ^ 2)) := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hpi := Real.pi_pos
  have hE : 8 * (k : ℝ) ^ 2 * ((n : ℕ) : ℝ) ^ 2 ≤ energy (cartan (ramp (n := n) ε)) := by
    rw [flux_quantized ε k hk]
    have hc := one_sub_cos_ge ε hε
    have hεk : ε = 2 * Real.pi * k / ((n : ℕ) : ℝ) := by field_simp; linarith
    have : ((n : ℕ) : ℝ) ^ 4 * (2 * ε ^ 2 / Real.pi ^ 2) = 8 * (k : ℝ) ^ 2 * ((n : ℕ) : ℝ) ^ 2 := by
      rw [hεk]; field_simp; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine ⟨hE, ?_⟩
  unfold bare
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hE hβ]

/-- **Per transverse column** the quantized flux costs at most `2π² k² / n`. -/
theorem column_energy (ε : ℝ) (k : ℤ) (hk : ε * ((n : ℕ) : ℝ) = 2 * Real.pi * k) :
    energy (cartan (ramp (n := n) ε)) / ((n : ℕ) : ℝ) ^ 3 ≤
      2 * Real.pi ^ 2 * (k : ℝ) ^ 2 / ((n : ℕ) : ℝ) := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  rw [flux_quantized ε k hk]
  have hc : 1 - Real.cos ε ≤ ε ^ 2 / 2 := by have := Real.one_sub_sq_div_two_le_cos (x := ε); linarith
  have hεk : ε = 2 * Real.pi * k / ((n : ℕ) : ℝ) := by field_simp; linarith
  rw [div_le_iff₀ (by positivity)]
  calc ((n : ℕ) : ℝ) ^ 4 * (1 - Real.cos ε) ≤ ((n : ℕ) : ℝ) ^ 4 * (ε ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * Real.pi ^ 2 * (k : ℝ) ^ 2 / ((n : ℕ) : ℝ) * ((n : ℕ) : ℝ) ^ 3 := by
        rw [hεk]; field_simp
        try ring

/-! ### Polyakov lines: the flux sector is not a holonomy phase -/

lemma rotS_mul (a b : ℝ) : smul3 (rotS a) (rotS b) = rotS (a + b) :=
  Subtype.ext (by show rot a * rot b = rot (a + b); exact rot_mul a b)

lemma Φ_rot_pow (a : ℝ) (m : ℕ) : Φ (rotS a) ^ m = Φ (rotS (m * a)) := by
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    apply Φ_ext
    rw [SUtwo.mat_one, mat_Φ]
    show (1 : Matrix (Fin 2) (Fin 2) ℂ) = SU2.φ (rot 0)
    rw [show rot 0 = 1 by ext <;> simp]; exact φ_one.symm
  | succ m ih =>
    rw [pow_succ, ih, ← Φ_mul, rotS_mul]; push_cast; ring_nf

/-- **Polyakov line of the flux configuration** in direction `0`. -/
theorem ramp_polyakov (ε : ℝ) (m : ℕ) (x : Site n) :
    travel (cartan (ramp ε)) x (List.replicate m (posDir 0)) = Φ (rotS (m * (ε * (x 1).val))) := by
  rw [← Φ_rot_pow]
  induction m generalizing x with
  | zero => simp [travel]
  | succ m ih =>
    rw [List.replicate_succ, travel, ih, pow_succ']
    have h1 : (x + (posDir 0).vec : Site n) 1 = x 1 := by simp [Step.vec, posDir, step_apply]
    rw [h1]
    rfl

/-- **Quantized sectors have trivial Polyakov lines**: `εn = 2πk` makes every straight line of `n`
steps in direction `0` the identity. -/
theorem flux_polyakov_trivial (ε : ℝ) (k : ℤ) (hk : ε * ((n : ℕ) : ℝ) = 2 * Real.pi * k) (x : Site n) :
    SUtwo.price (travel (cartan (ramp ε)) x (List.replicate (n : ℕ) (posDir 0))) = 0 := by
  rw [ramp_polyakov, price_Φ]
  show 1 - Real.cos (((n : ℕ) : ℝ) * (ε * (x 1).val)) = 0
  rw [show ((n : ℕ) : ℝ) * (ε * (x 1).val) = ((k * (x 1).val : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast
    rw [show ((n : ℕ) : ℝ) * (ε * ((x 1).val : ℝ)) = (ε * ((n : ℕ) : ℝ)) * (x 1).val by ring, hk]
    ring]
  rw [Real.cos_int_mul_two_pi]; ring

end

end Foundations.Substitutions.WilsonTick.Orient
