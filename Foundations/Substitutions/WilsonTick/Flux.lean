import Foundations.Substitutions.WilsonTick.Jacobi

/-! The term that blocks a fixed-physical-time estimate: constant flux across the slab.

Tracing the signed center mismatch through a slab with common exterior, the mode with zero
transverse momentum is a constant field strength across the slab. On the actual SU(2) action it is
an exact fixed point of the staple-center map.

* `squat_cartan`, `sq_cartan`: on a Cartan configuration the staple of face `p` at `e` is
  `e^{i (σ_p (d₁θ)_p - θ_e)}`, `σ_p = inc(p, e)`.
* `maxwell_center`: if the compact lattice Maxwell equation
  `Σ_{p ∋ e} inc(p,e) sin (d₁θ)_p = 0` holds at `e` and `Σ_{p ∋ e} cos (d₁θ)_p > 0`, the link sits
  exactly at its staple center: `c_e = e^{iθ_e} = U_e`.
* `ramp`: `θ(x, 0) = ε x₁` (other directions `0`); its oriented face angle is `-ε` on the `(0,1)`
  faces away from the seam and `0` on the others.
* `ramp_center`: at every interior link `(x, 0)` (`1 ≤ x₁ < n - 1`) and every `|ε| < π/2` the link is
  exactly at its center; `ramp_cdev`: `β ‖U_e - Ĉ_e‖² = 0`.
* `ramp_price`: the interior `(0,1)` plaquettes carry the gauge-invariant price `1 - cos ε`: a
  constant physical flux, not a gauge direction.
* `ramp_transmit`: against the trivial configuration (`ε = 0`), the center mismatch equals the link
  mismatch `e^{iε x₁} - 1` at every interior slice: the center map transmits boundary flux across
  the slab with factor exactly `1`.
So neither the linear Jacobi part nor the full classical action contracts this mode; any decay of
constant flux across a fixed physical width must come from the fluctuation (entropic) part of the
conditional Wilson integral around the flux background.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

/-- The real part as a linear map. -/
def reL : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun q := q.re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : Side}

lemma sgn_cases (p : Face (Per n)) (k : Fin 4) : sgn p k = 1 ∨ sgn p k = -1 := by
  unfold sgn; split_ifs <;> simp

lemma cos_sgn (p : Face (Per n)) (k : Fin 4) (F : ℝ) : Real.cos (sgn p k * F) = Real.cos F := by
  rcases sgn_cases p k with h | h <;> rw [h] <;> simp [Real.cos_neg]

lemma sin_sgn (p : Face (Per n)) (k : Fin 4) (F : ℝ) :
    Real.sin (sgn p k * F) = sgn p k * Real.sin F := by
  rcases sgn_cases p k with h | h <;> rw [h] <;> simp [Real.sin_neg]

/-- The staple of a Cartan configuration. -/
lemma squat_cartan (θ : Edge (Site n) → ℝ) (p : Face (Per n)) (k : Fin 4) :
    squat (cartan θ) p k = rot (sgn p k * d1 θ p - θ (flink p k)) := by
  have hsum : sgn p (k + 1) * θ (flink p (k + 1)) + sgn p (k + 2) * θ (flink p (k + 2)) +
      sgn p (k + 3) * θ (flink p (k + 3)) = d1 θ p - sgn p k * θ (flink p k) :=
    rot_sum (fun j => sgn p j * θ (flink p j)) k
  have hprod : qread (cartan θ) p (k + 1) * qread (cartan θ) p (k + 2) * qread (cartan θ) p (k + 3) =
      rot (d1 θ p - sgn p k * θ (flink p k)) := by
    rw [qread_cartan, qread_cartan, qread_cartan, rot_mul, rot_mul, hsum]
  have hs := sgn_sq p k
  unfold squat
  split_ifs with hneg
  · rw [hprod, star_rot]
    have : sgn p k = -1 := by unfold sgn; rw [if_pos hneg]
    rw [this]; congr 1; ring
  · rw [hprod]
    have : sgn p k = 1 := by unfold sgn; rw [if_neg hneg]
    rw [this]; congr 1; ring

/-- The imaginary unit. -/
def iQ : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

@[simp] lemma iQ_re : iQ.re = 0 := rfl
@[simp] lemma iQ_imI : iQ.imI = 1 := rfl
@[simp] lemma iQ_imJ : iQ.imJ = 0 := rfl
@[simp] lemma iQ_imK : iQ.imK = 0 := rfl

lemma rot_decomp (a : ℝ) : rot a = Real.cos a • (1 : ℍ[ℝ]) + Real.sin a • iQ := by
  ext <;> simp [Quaternion.re_smul]

lemma mul_comm_rot (a b : ℝ) : rot a * rot b = rot b * rot a := by rw [rot_mul, rot_mul, add_comm]

/-- **Exact center on the compact Maxwell equation**. -/
theorem maxwell_center (hn : 2 ≤ (n : ℕ)) (θ : Edge (Site n) → ℝ) (e : Edge (Site n))
    (hM : ∑ p ∈ through e, inc p e * Real.sin (d1 θ p) = 0)
    (hC : 0 < ∑ p ∈ through e, Real.cos (d1 θ p)) :
    cq e (cartan θ) = rot (θ e) := by
  set C := ∑ p ∈ through e, Real.cos (d1 θ p)
  have hsq : sq (cartan θ) e = C • rot (-θ e) := by
    unfold sq
    rw [Finset.sum_congr rfl fun p hp => by
      rw [squat_cartan, pos_spec e p hp, sub_eq_add_neg, ← rot_mul, mul_comm_rot]]
    rw [← Finset.mul_sum]
    have hW : ∑ p ∈ through e, rot (sgn p (pos e p) * d1 θ p) = C • (1 : ℍ[ℝ]) := by
      simp_rw [rot_decomp, cos_sgn, sin_sgn]
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
      have hM' : ∑ p ∈ through e, sgn p (pos e p) * Real.sin (d1 θ p) = 0 := by
        rw [← hM]; exact Finset.sum_congr rfl fun p hp => by rw [inc_through hn e p hp]
      rw [hM', zero_smul, add_zero]
    rw [hW, mul_smul_comm, mul_one]
  have hnorm : ‖sq (cartan θ) e‖ = C := by
    rw [hsq, norm_smul, rot_norm, mul_one, Real.norm_of_nonneg hC.le]
  unfold cq
  rw [hnorm, hsq, Quaternion.star_smul, star_rot, neg_neg, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]

/-! ### The constant-flux ramp -/

/-- The ramp profile. -/
def rampf (ε : ℝ) (t : Per n) : ℝ := ε * (t.val : ℝ)

/-- The constant-flux configuration angles. -/
def ramp (ε : ℝ) : Edge (Site n) → ℝ := slow (rampf ε)

lemma val_succ' (t : Per n) (h : t.val + 1 < (n : ℕ)) : (t + 1).val = t.val + 1 := by
  have h1 : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add_of_lt (by rw [h1]; exact h), h1]

lemma val_pred (t : Per n) (h1 : 1 ≤ t.val) : (t - 1).val + 1 = t.val := by
  have hn : 2 ≤ (n : ℕ) := by have := ZMod.val_lt t; omega
  have hone : (1 : Per n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_eq_of_lt (by omega)
  have hs : t - 1 + 1 = t := sub_add_cancel t 1
  have hv : t.val = ((t - 1).val + 1) % (n : ℕ) := by
    conv_lhs => rw [← hs]
    rw [ZMod.val_add, hone]
  rcases Nat.lt_or_ge ((t - 1).val + 1) (n : ℕ) with h | h
  · rw [hv, Nat.mod_eq_of_lt h]
  · have : (t - 1).val + 1 = (n : ℕ) := by have := ZMod.val_lt (t - 1); omega
    rw [this, Nat.mod_self] at hv; omega

lemma rampf_step (ε : ℝ) (t : Per n) (h : t.val + 1 < (n : ℕ)) :
    rampf ε t - rampf ε (t + 1) = -ε := by
  unfold rampf; rw [val_succ' t h]; push_cast; ring

lemma rampf_step' (ε : ℝ) (t : Per n) (h1 : 1 ≤ t.val) :
    rampf ε (t - 1) - rampf ε (t - 1 + 1) = -ε := by
  rw [sub_add_cancel]
  unfold rampf
  have := val_pred t h1
  have : ((t - 1).val : ℝ) = (t.val : ℝ) - 1 := by
    rw [← this]; push_cast; ring
  rw [this]; ring

/-- Face angles of the ramp through an interior link. -/
lemma ramp_angle (ε : ℝ) (x : Site n) (h1 : 1 ≤ (x 1).val) (h2 : (x 1).val + 1 < (n : ℕ))
    (p : Face (Per n)) (hp : p ∈ through ((x, 0) : Edge (Site n))) :
    d1 (ramp ε) p = 0 ∨ d1 (ramp ε) p = -ε := by
  classical
  unfold ramp
  rw [d1_slow]
  split_ifs with hax
  · right
    obtain ⟨k, hk⟩ : ∃ k, flink p k = ((x, 0) : Edge (Site n)) := by simpa [through] using hp
    obtain ⟨y, q⟩ := p
    simp only at hax
    subst hax
    obtain ⟨f0, f1, f2, f3⟩ := flink_vals ((y, ax01) : Face (Per n))
    try simp only at f0 f1 f2 f3 ⊢
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    rcases hk4 with rfl | rfl | rfl | rfl
    · rw [f0] at hk
      have hy : y = x := (Prod.ext_iff.mp hk).1
      subst hy
      exact rampf_step ε _ h2
    · rw [f1] at hk; exact absurd (Prod.ext_iff.mp hk).2 (by simp [ax01])
    · rw [f2] at hk
      have hy : y + step 1 = x := (Prod.ext_iff.mp hk).1
      have hy1 : y 1 = x 1 - 1 := by
        rw [← hy]; simp [step_apply]
      try simp only
      rw [hy1]
      exact rampf_step' ε _ h1
    · rw [f3] at hk; exact absurd (Prod.ext_iff.mp hk).2 (by simp [ax01])
  · left; rfl

lemma inc_ax01 (y x : Site n) :
    inc ((y, ax01) : Face (Per n)) ((x, 0) : Edge (Site n)) =
      (if y = x then 1 else 0) - (if y + step 1 = x then 1 else 0) := by
  obtain ⟨f0, f1, f2, f3⟩ := flink_vals ((y, ax01) : Face (Per n))
  unfold inc sgn
  rw [Fin.sum_univ_four, f0, f1, f2, f3]
  simp [fsteps, posDir, negDir, ax01, Prod.ext_iff]
  split_ifs <;> ring

/-- The incidence-weighted sum of a field supported on `(0,1)` faces. -/
lemma inc_sum (x : Site n) (φ : Face (Per n) → ℝ) (hφ : ∀ p, p.2 ≠ ax01 → φ p = 0) :
    ∑ p, inc p ((x, 0) : Edge (Site n)) * φ p = φ (x, ax01) - φ (x - step 1, ax01) := by
  classical
  rw [Fintype.sum_prod_type]
  have hin : ∀ y : Site n, ∑ a : PlaqAxes, inc (y, a) ((x, 0) : Edge (Site n)) * φ (y, a) =
      inc (y, ax01) ((x, 0) : Edge (Site n)) * φ (y, ax01) := fun y =>
    sum_axes _ _ fun a => by
      split_ifs with h
      · rw [h]
      · rw [hφ (y, a) h, mul_zero]
  simp_rw [hin, inc_ax01, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  have e2 : ∀ y : Site n, (y + step 1 = x) ↔ (y = x - step 1) := fun y => eq_sub_iff_add_eq.symm
  simp_rw [e2]
  simp

/-- **The ramp sits at its staple centers** at every interior link, for every `|ε| < π/2`. -/
theorem ramp_center (hn : 2 ≤ (n : ℕ)) (ε : ℝ) (hε : |ε| < Real.pi / 2) (x : Site n)
    (h1 : 1 ≤ (x 1).val) (h2 : (x 1).val + 1 < (n : ℕ)) :
    cq ((x, 0) : Edge (Site n)) (cartan (ramp ε)) = rot (ramp ε (x, 0)) := by
  apply maxwell_center hn
  · -- compact Maxwell equation
    rw [Finset.sum_subset (Finset.subset_univ (through ((x, 0) : Edge (Site n)))) fun p _ hp => by
      rw [inc_not_through _ p hp, zero_mul]]
    rw [inc_sum x (fun p => Real.sin (d1 (ramp ε) p)) fun p hp => by
      try simp only
      unfold ramp; rw [d1_slow, if_neg hp, Real.sin_zero]]
    try simp only
    unfold ramp
    rw [d1_slow, d1_slow, if_pos rfl, if_pos rfl]
    try simp only
    have hx1 : (x - step 1 : Site n) 1 = x 1 - 1 := by simp [step_apply]
    rw [hx1, rampf_step ε _ h2, rampf_step' ε _ h1]; ring
  · -- positive cosine sum
    have hcos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le ε],
      by linarith [le_abs_self ε]⟩
    have hne := through_nonempty ((x, 0) : Edge (Site n))
    refine lt_of_lt_of_le (mul_pos (by exact_mod_cast hne.card_pos : (0 : ℝ) < (through ((x, 0) : Edge (Site n))).card) hcos) ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    rcases ramp_angle ε x h1 h2 p hp with h | h
    · rw [h, Real.cos_zero]; exact Real.cos_le_one ε
    · rw [h, Real.cos_neg]

/-- The link equals its center: `β ‖U_e - Ĉ_e‖² = 0` at interior links. -/
theorem ramp_cdev (hn : 2 ≤ (n : ℕ)) (β ε : ℝ) (hε : |ε| < Real.pi / 2) (x : Site n)
    (h1 : 1 ≤ (x 1).val) (h2 : (x 1).val + 1 < (n : ℕ)) :
    cdev β ((x, 0) : Edge (Site n)) (cartan (ramp ε)) = 0 := by
  unfold cdev
  rw [cdist, lift_cartan, ramp_center hn ε hε x h1 h2]
  simp

/-- **Gauge-invariant flux**: the interior `(0,1)` plaquettes have price `1 - cos ε`. -/
theorem ramp_price (ε : ℝ) (y : Site n) (h2 : (y 1).val + 1 < (n : ℕ)) :
    SUtwo.price (faceValue (cartan (ramp ε)) ((y, ax01) : Face (Per n))) = 1 - Real.cos ε := by
  have h := face_price (cartan (ramp ε)) ((y, ax01) : Face (Per n))
  rw [norm_sub_one_sq _ (fq_norm _ _), fq_cartan, rot_re] at h
  have hd : d1 (ramp ε) ((y, ax01) : Face (Per n)) = -ε := by
    unfold ramp; rw [d1_slow, if_pos rfl]; exact rampf_step ε _ h2
  rw [hd, Real.cos_neg] at h
  linarith

/-- **Transmission with factor one**: against the trivial configuration (`ε = 0`), the center
mismatch at every interior link equals the link mismatch `e^{iε x₁} - 1`. -/
theorem ramp_transmit (hn : 2 ≤ (n : ℕ)) (ε : ℝ) (hε : |ε| < Real.pi / 2) (x : Site n)
    (h1 : 1 ≤ (x 1).val) (h2 : (x 1).val + 1 < (n : ℕ)) :
    cq ((x, 0) : Edge (Site n)) (cartan (ramp ε)) - cq ((x, 0) : Edge (Site n)) (cartan (ramp 0)) =
      (lift (cartan (ramp ε) (x, 0)) : ℍ[ℝ]) - lift (cartan (ramp 0) (x, 0)) := by
  rw [ramp_center hn ε hε x h1 h2, ramp_center hn 0 (by simp [Real.pi_pos]) x h1 h2,
    lift_cartan, lift_cartan]

end

end Foundations.Substitutions.WilsonTick.Orient
