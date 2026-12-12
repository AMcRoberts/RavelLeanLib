import Foundations.Substitutions.WilsonTick.Block

/-! The signed center mismatch traced through the actual SU(2) block.

For a configuration `U` lift each link to a unit quaternion and let `A^a e` (`a = i, j, k`) be its
imaginary components (`comp`). For a face `p` through `e` the staple quaternion is a product of the
three other link factors `q_j = 1 + y_j`; write `q₁q₂q₃ = 1 + Σ y_j + R₃` with the nonlinear remainder
`‖R₃‖ ≤ Π(1 + ‖y_j‖) - 1 - Σ‖y_j‖` (`SU2.prod_remainder`).

* `face_im`: `Im_a (staple quaternion of p at e) = σ_e (d₁A^a)_p - A^a_e + σ_e Im_a R₃`, with the
  orientation `σ_e = ±1` of `e` in `p`.
* `inc_through`, `L_through`, `D_through`: the incidence of `e` in a face through it is `σ_e`
  (`n ≥ 2`), so `(d₁ᵀ d₁ A)_e = Σ_{p ∋ e} σ_e (d₁A)_p` and `D_e = |{p ∋ e}|`.
* `staple_im`: `Im_a s_e = (d₁ᵀd₁ A^a)_e - D_e A^a_e + ρ^a_e`, `|ρ^a_e| ≤ Σ_{p ∋ e} r_p`.
* `center_im`: `‖s_e‖ Im_a c_e = D_e · center(A^a)_e - ρ^a_e`, where `center A = A - D⁻¹ d₁ᵀ d₁ A` is the
  signed Jacobi center of `Linear`: the actual staple center is the signed Jacobi center up to the
  explicit nonlinear remainder.
* `signed_mismatch`: for two replicas,
  `‖s_e‖ Im_a c_e - ‖s'_e‖ Im_a c'_e = D_e · center(A^a - A'^a)_e - (ρ^a_e - ρ'^a_e)`, and
  `center_local`: `center(h)_e` only involves `h` on `e` and on the links sharing a face with `e`, with
  the signed grouped coefficients `inc p e · inc p e'`; links of the common exterior (`h = 0` there)
  drop out. Pure gauge differences `h = d₀ λ` are fixed (`Linear.center_fixed`): they are the gauge
  quotient, not a decaying mode.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

/-! ### Imaginary components as linear maps -/

/-- The `a`-th imaginary component. -/
def imL (a : Fin 3) : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := match a with
    | 0 => q.imI
    | 1 => q.imJ
    | 2 => q.imK
  map_add' x y := by fin_cases a <;> simp
  map_smul' c x := by fin_cases a <;> simp

lemma imL_star (a : Fin 3) (q : ℍ[ℝ]) : imL a (star q) = -imL a q := by
  fin_cases a <;> simp [imL]

lemma imL_one (a : Fin 3) : imL a 1 = 0 := by fin_cases a <;> simp [imL]

lemma imL_le (a : Fin 3) (q : ℍ[ℝ]) : |imL a q| ≤ ‖q‖ := by
  have h := SU2.norm_sq_eq q
  rw [← Real.sqrt_sq (norm_nonneg q), h, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases a <;> simp [imL] <;> nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

variable {n : Side}

lemma comp_imL (U : Config SUtwo n) (a : Fin 3) (e : Edge (Site n)) :
    comp U a e = imL a (lift (U e)) := by
  fin_cases a <;> rfl

lemma qread_im (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) (a : Fin 3) :
    imL a (qread U p j) = sgn p j * comp U a (flink p j) := by
  rw [comp_imL]
  unfold qread sgn
  split_ifs <;> simp [imL_star]

lemma sgn_sq (p : Face (Per n)) (k : Fin 4) : sgn p k * sgn p k = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-! ### One face -/

/-- The three-factor nonlinear remainder. -/
def R3 (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) - 1 -
    (xdev U p (k + 1) + xdev U p (k + 2) + xdev U p (k + 3))

/-- Its size bound. -/
def r3 (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℝ :=
  (1 + ‖xdev U p (k + 1)‖) * (1 + ‖xdev U p (k + 2)‖) * (1 + ‖xdev U p (k + 3)‖) - 1 -
    (‖xdev U p (k + 1)‖ + ‖xdev U p (k + 2)‖ + ‖xdev U p (k + 3)‖)

lemma R3_le (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ‖R3 U p k‖ ≤ r3 U p k := by
  have h := SU2.prod_remainder [xdev U p (k + 1), xdev U p (k + 2), xdev U p (k + 3)]
  have e1 : ([xdev U p (k + 1), xdev U p (k + 2), xdev U p (k + 3)].map (1 + ·)).prod =
      qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) := by
    simp [xdev, mul_assoc]
  have e2 : [xdev U p (k + 1), xdev U p (k + 2), xdev U p (k + 3)].sum =
      xdev U p (k + 1) + xdev U p (k + 2) + xdev U p (k + 3) := by simp [add_assoc]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  simp [r3]; ring

lemma rot_sum (g : Fin 4 → ℝ) (k : Fin 4) : g (k + 1) + g (k + 2) + g (k + 3) = (∑ j, g j) - g k := by
  have h : ∑ j, g (k + j) = ∑ j, g j := Fintype.sum_equiv (Equiv.addLeft k) _ _ (fun _ => rfl)
  rw [Fin.sum_univ_four] at h
  rw [← h]; simp; ring

/-- **One face, signed**: `Im_a staple = σ_k (d₁A)_p - A_e + σ_k Im_a R₃` (`e` read at step `k`). -/
theorem face_im (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) (a : Fin 3) :
    imL a (squat U p k) = sgn p k * d1 (comp U a) p - comp U a (flink p k) +
      sgn p k * imL a (R3 U p k) := by
  have hprod : qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3) =
      1 + (xdev U p (k + 1) + xdev U p (k + 2) + xdev U p (k + 3)) + R3 U p k := by
    unfold R3; abel
  have hlin : imL a (xdev U p (k + 1) + xdev U p (k + 2) + xdev U p (k + 3)) =
      d1 (comp U a) p - sgn p k * comp U a (flink p k) := by
    simp only [map_add, xdev, map_sub, imL_one, sub_zero, qread_im]
    unfold d1
    exact rot_sum (fun j => sgn p j * comp U a (flink p j)) k
  have hq : imL a (qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)) =
      d1 (comp U a) p - sgn p k * comp U a (flink p k) + imL a (R3 U p k) := by
    rw [hprod, map_add, map_add, imL_one, zero_add, hlin]
  have hs := sgn_sq p k
  unfold squat
  split_ifs with hneg
  · rw [imL_star, hq]
    have : sgn p k = -1 := by unfold sgn; rw [if_pos hneg]
    rw [this]; ring
  · rw [hq]
    have : sgn p k = 1 := by unfold sgn; rw [if_neg hneg]
    rw [this]; ring

/-! ### Incidence of a link in the faces through it -/

lemma inc_through (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) (p : Face (Per n)) (hp : p ∈ through e) :
    inc p e = sgn p (pos e p) := by
  classical
  unfold inc
  have hk : ∀ k, flink p k = e ↔ k = pos e p := fun k =>
    ⟨fun h => flink_inj hn p (h.trans (pos_spec e p hp).symm), fun h => h ▸ pos_spec e p hp⟩
  simp_rw [hk]
  simp

lemma inc_not_through (e : Edge (Site n)) (p : Face (Per n)) (hp : p ∉ through e) : inc p e = 0 := by
  classical
  unfold inc
  refine Finset.sum_eq_zero fun k _ => ?_
  have : flink p k ≠ e := fun h => hp (by simp [through]; exact ⟨k, h⟩)
  simp [this]

lemma L_through (hn : 2 ≤ (n : ℕ)) (A : Edge (Site n) → ℝ) (e : Edge (Site n)) :
    L A e = ∑ p ∈ through e, sgn p (pos e p) * d1 A p := by
  unfold L
  rw [← Finset.sum_subset (Finset.subset_univ (through e)) fun p _ hp => by
    rw [inc_not_through e p hp, zero_mul]]
  exact Finset.sum_congr rfl fun p hp => by rw [inc_through hn e p hp]

lemma D_through (hn : 2 ≤ (n : ℕ)) (e : Edge (Site n)) : D e = (through e).card := by
  unfold D
  rw [← Finset.sum_subset (Finset.subset_univ (through e)) fun p _ hp => by
    rw [inc_not_through e p hp]; ring]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun p hp => by rw [inc_through hn e p hp, pow_two, sgn_sq]; simp

/-! ### The staple and the center -/

/-- The signed remainder of the summed staple. -/
def rho (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) : ℝ :=
  ∑ p ∈ through e, sgn p (pos e p) * imL a (R3 U p (pos e p))

lemma rho_le (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) :
    |rho U e a| ≤ ∑ p ∈ through e, r3 U p (pos e p) := by
  unfold rho
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  have : |sgn p (pos e p)| = 1 := by unfold sgn; split_ifs <;> norm_num
  rw [this, one_mul]
  exact (imL_le a _).trans (R3_le U p _)

/-- **Signed staple**: `Im_a s_e = (d₁ᵀd₁A^a)_e - D_e A^a_e + ρ^a_e`. -/
theorem staple_im (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) :
    imL a (sq U e) = L (comp U a) e - D e * comp U a e + rho U e a := by
  unfold sq
  rw [map_sum, L_through hn, D_through hn, rho]
  rw [Finset.sum_congr rfl fun p hp => by rw [face_im, pos_spec e p hp]]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

lemma cq_im (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) :
    ‖sq U e‖ * imL a (cq e U) = -imL a (sq U e) := by
  unfold cq
  rw [map_smul, imL_star, smul_eq_mul]
  by_cases hs : sq U e = 0
  · fin_cases a <;> simp [hs, imL]
  · have : ‖sq U e‖ ≠ 0 := norm_ne_zero_iff.mpr hs
    field_simp

/-- **The actual staple center is the signed Jacobi center up to the nonlinear remainder**:
`‖s_e‖ Im_a c_e = D_e · center(A^a)_e - ρ^a_e`. -/
theorem center_im (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3)
    (hD : D e ≠ 0) :
    ‖sq U e‖ * imL a (cq e U) = D e * center (comp U a) e - rho U e a := by
  rw [cq_im, staple_im hn]
  unfold center
  field_simp
  ring

lemma L_sub (A A' : Edge (Site n) → ℝ) (e : Edge (Site n)) : L (A - A') e = L A e - L A' e := by
  unfold L d1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma center_sub (A A' : Edge (Site n) → ℝ) (e : Edge (Site n)) :
    center (A - A') e = center A e - center A' e := by
  unfold center; rw [L_sub]; simp only [Pi.sub_apply]; ring

/-- **Signed mismatch of two replicas**:
`‖s_e‖ Im_a c_e - ‖s'_e‖ Im_a c'_e = D_e · center(A^a - A'^a)_e - (ρ^a_e - ρ'^a_e)`. -/
theorem signed_mismatch (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3)
    (hD : D e ≠ 0) :
    ‖sq U e‖ * imL a (cq e U) - ‖sq U' e‖ * imL a (cq e U') =
      D e * center (comp U a - comp U' a) e - (rho U e a - rho U' e a) := by
  rw [center_im hn U e a hD, center_im hn U' e a hD, center_sub]; ring

/-- **Locality with grouped signed coefficients**:
`D_e center(h)_e = D_e h_e - Σ_{p ∋ e} Σ_k inc(p,e) σ_k h(link p k)`; in particular only `e` and the
links sharing a face with `e` enter, and a difference vanishing on the common exterior contributes
nothing from it. -/
theorem center_local (hn : 2 ≤ (n : ℕ)) (h : Edge (Site n) → ℝ) (e : Edge (Site n)) (hD : D e ≠ 0) :
    D e * center h e = D e * h e - ∑ p ∈ through e, ∑ k, sgn p (pos e p) * sgn p k * h (flink p k) := by
  unfold center
  rw [L_through hn]
  field_simp
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold d1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end

end Foundations.Substitutions.WilsonTick.Orient
