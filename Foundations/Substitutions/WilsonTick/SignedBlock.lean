import Foundations.Substitutions.WilsonTick.BlockCurv

/-! The signed block curvature with exact orientations: the singlet channel and the nonlinear term.

At link `e = flink p k` the conditional star mean uses `F^e_p = Im(U_e W_p)` (`Cancel`). Here its
exact relation to the plaquette is established and the block sum is carried with orientations.

* `based_F`: `Im_a(U_e W_p) = sgn_k · Im_a(h_{p,k})`, where `h_{p,k}` is the plaquette holonomy based at
  the tail of the link (`bhol`): the cyclic product starting at `k` for a positive step, and at `k+1`
  (conjugated) for a negative step.
* `sum_sgn`: `Σ_k sgn_k = 0`.
* `signed_block`: for any plaquette coefficients `B_p`, star coefficients `B̄_e`, based fields `H_{p,k}`
  and a reference `G_p`,
  `Σ_e Σ_{p ∋ e} (B_p - B̄_e)·sgn·H = -Σ_p G_p·(d₁ B̄)_p + Σ_p Σ_k (B_p - B̄_{e_k})·sgn_k (H_{p,k} - G_p)`:
  the plaquette coefficient `B_p` cancels exactly, and only the curl of the star coefficient remains.
  A direction-constant (singlet) `B̄` has `d₁ B̄ = 0` (`d1_dirconst`).
* `d1_pair`: `Σ_p d₁A·d₁C = Σ_e A·(d₁ᵀ d₁ C)`.
* `im_fq`: `Im_a(fq) = d₁(A^a) + ρ_a`, `|ρ_a| ≤ rem_p` (`Nonlinear.face_split`).
* `signed_block_actual`: on the actual configuration,
  `Σ_e Σ_{p ∋ e} (B_p - B̄_e)·F^e_p = -Σ_a Σ_e A^a_e (L B̄^a)_e - Σ_p ρ_p·(d₁ B̄)_p + rotation`,
  with the linear term second order in `B̄`, the nonlinear term `|ρ| ≤ rem`, and
* `cycR_conj`, `conj_close`, `rot_bound`: `|Im_a h_{p,k} - Im_a fq_p| ≤ 2 ‖fq_p - 1‖ Σ_i ‖q_i - 1‖`.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge

noncomputable section

set_option autoImplicit false

variable {n : Side}

/-! ### The based holonomy and the orientation identity -/

/-- The cyclic product of the face reads starting at `k`. -/
def cycR (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  qread U p k * qread U p (k + 1) * qread U p (k + 2) * qread U p (k + 3)

/-- The plaquette holonomy based at the tail of the `k`-th link. -/
def bhol (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) : ℍ[ℝ] :=
  if (fsteps p k).neg then cycR U p (k + 1) else cycR U p k

lemma fin4_more (k : Fin 4) : k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k + 3 ∧ k + 1 + 3 = k := by
  fin_cases k <;> decide

/-- **Orientation identity**: `Im_a(U_e W_p) = sgn_k Im_a(h_{p,k})`. -/
theorem based_F (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) (a : Fin 3) :
    imL a ((lift (U (flink p k)) : ℍ[ℝ]) * squat U p k) = sgn p k * imL a (bhol U p k) := by
  obtain ⟨e2, e3, e4⟩ := fin4_more k
  unfold bhol sgn
  cases h : (fsteps p k).neg
  · have hq : qread U p k = lift (U (flink p k)) := by unfold qread; rw [h]; rfl
    simp only [squat, h, Bool.false_eq_true, if_false, one_mul]
    unfold cycR; rw [hq]; simp only [mul_assoc]
  · have hq : qread U p k = star (lift (U (flink p k)) : ℍ[ℝ]) := by unfold qread; rw [h]; rfl
    simp only [squat, h, if_true]
    have hx : (lift (U (flink p k)) : ℍ[ℝ]) = star (qread U p k) := by rw [hq, star_star]
    rw [hx, ← star_mul, imL_star]
    unfold cycR
    rw [e2, e3, e4]
    simp only [mul_assoc, neg_one_mul]

lemma sum_sgn (p : Face (Per n)) : ∑ k, sgn p k = 0 := by
  simp [sgn, fsteps, Fin.sum_univ_four, posDir, negDir]

lemma pos_flink (hn : 2 ≤ (n : ℕ)) (p : Face (Per n)) (k : Fin 4) : pos (flink p k) p = k := by
  have hp : p ∈ through (flink p k) := by simp [through]
  exact flink_inj hn p (pos_spec _ p hp)

/-! ### The signed block identity -/

/-- **Signed block identity**: the plaquette coefficient cancels; only `d₁ B̄` remains. -/
theorem signed_block (hn : 2 ≤ (n : ℕ)) (B : Face (Per n) → Fin 3 → ℝ)
    (Bb : Edge (Site n) → Fin 3 → ℝ) (H : Face (Per n) → Fin 4 → Fin 3 → ℝ)
    (G : Face (Per n) → Fin 3 → ℝ) :
    ∑ e, ∑ p ∈ through e, ∑ a : Fin 3, (B p a - Bb e a) * (sgn p (pos e p) * H p (pos e p) a) =
      -∑ p, ∑ a : Fin 3, G p a * d1 (fun e => Bb e a) p +
        ∑ p, ∑ k : Fin 4, ∑ a : Fin 3, (B p a - Bb (flink p k) a) * (sgn p k * (H p k a - G p a)) := by
  rw [double_count hn (fun e p => ∑ a : Fin 3, (B p a - Bb e a) * (sgn p (pos e p) * H p (pos e p) a))]
  simp only [pos_flink hn]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := sum_sgn p
  simp only [Fin.sum_univ_four] at hs
  simp only [d1, Fin.sum_univ_four, Fin.sum_univ_three]
  linear_combination (G p 0 * B p 0 + G p 1 * B p 1 + G p 2 * B p 2) * hs

/-- A direction-constant (singlet) star coefficient has zero curl. -/
theorem d1_dirconst (b : Axis → ℝ) (p : Face (Per n)) : d1 (fun e : Edge (Site n) => b e.2) p = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := flink_vals p
  simp only [d1, Fin.sum_univ_four, h0, h1, h2, h3, sgn, fsteps, posDir, negDir]
  simp

/-- `Σ_p d₁A·d₁C = Σ_e A·(d₁ᵀ d₁ C)`. -/
theorem d1_pair (A C : Edge (Site n) → ℝ) : ∑ p, d1 A p * d1 C p = ∑ e, A e * L C e := by
  simp_rw [d1_eq A, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold L
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ### Linear and nonlinear parts of the reference field strength -/

/-- The nonlinear plaquette remainder in color `a`. -/
def rhoF (U : Config SUtwo n) (p : Face (Per n)) (a : Fin 3) : ℝ := imL a ((fq U p - 1) - lin U p)

lemma rhoF_le (U : Config SUtwo n) (p : Face (Per n)) (a : Fin 3) : |rhoF U p a| ≤ rem U p := by
  unfold rhoF
  refine le_trans ?_ (face_split U p)
  have := im_sum_le ((fq U p - 1) - lin U p)
  have h1 : imL a ((fq U p - 1) - lin U p) ^ 2 ≤ ‖(fq U p - 1) - lin U p‖ ^ 2 := by
    refine le_trans ?_ this
    exact Finset.single_le_sum (f := fun a => imL a ((fq U p - 1) - lin U p) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |> fun h => abs_le.mpr h

theorem im_fq (U : Config SUtwo n) (p : Face (Per n)) (a : Fin 3) :
    imL a (fq U p) = d1 (comp U a) p + rhoF U p a := by
  unfold rhoF
  have hl : imL a (lin U p) = d1 (comp U a) p := by
    obtain ⟨h0, h1, h2⟩ := lin_im U p
    fin_cases a
    · exact h0
    · exact h1
    · exact h2
  rw [map_sub, map_sub, imL_one, hl]; ring

/-- **The signed block curvature on the actual configuration.** -/
theorem signed_block_actual (hn : 2 ≤ (n : ℕ)) (U : Config SUtwo n) (B : Face (Per n) → Fin 3 → ℝ)
    (Bb : Edge (Site n) → Fin 3 → ℝ) :
    ∑ e, ∑ p ∈ through e, ∑ a : Fin 3,
        (B p a - Bb e a) * imL a ((lift (U e) : ℍ[ℝ]) * squat U p (pos e p)) =
      -(∑ a : Fin 3, ∑ e, comp U a e * L (fun e => Bb e a) e) -
        ∑ p, ∑ a : Fin 3, rhoF U p a * d1 (fun e => Bb e a) p +
        ∑ p, ∑ k : Fin 4, ∑ a : Fin 3, (B p a - Bb (flink p k) a) *
          (sgn p k * (imL a (bhol U p k) - imL a (fq U p))) := by
  have hF : ∀ e, ∀ p ∈ through e, ∀ a : Fin 3,
      (B p a - Bb e a) * imL a ((lift (U e) : ℍ[ℝ]) * squat U p (pos e p)) =
        (B p a - Bb e a) * (sgn p (pos e p) * imL a (bhol U p (pos e p))) := by
    intro e p hp a
    have := based_F U p (pos e p) a
    rw [pos_spec e p hp] at this
    rw [this]
  rw [Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p hp =>
    Finset.sum_congr rfl fun a _ => hF e p hp a]
  rw [signed_block hn B Bb (fun p k a => imL a (bhol U p k)) (fun p a => imL a (fq U p))]
  congr 1
  simp_rw [im_fq, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun p a => d1 (comp U a) p * d1 (fun e => Bb e a) p)]
  simp_rw [d1_pair]
  ring

/-! ### The corner-rotation term -/

lemma conj_close {g P : ℍ[ℝ]} (hg : ‖g‖ = 1) : ‖star g * P * g - P‖ ≤ 2 * ‖P - 1‖ * ‖g - 1‖ := by
  have e : star g * P * g - P = star g * ((P - 1) * (g - 1) - (g - 1) * (P - 1)) := by
    have hs : star g * g = 1 := star_mul_unit hg
    rw [show star g * ((P - 1) * (g - 1) - (g - 1) * (P - 1)) =
      star g * P * g - star g * g * P by noncomm_ring, hs, one_mul]
  rw [e, norm_mul, _root_.norm_star, hg, one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]; linarith

lemma qsum_bound (U : Config SUtwo n) (p : Face (Per n)) :
    ‖qread U p 0 * qread U p 1 * qread U p 2 - 1‖ ≤ ∑ i, ‖qread U p i - 1‖ ∧
      ‖qread U p 0 * qread U p 1 - 1‖ ≤ ∑ i, ‖qread U p i - 1‖ ∧
      ‖qread U p 0 - 1‖ ≤ ∑ i, ‖qread U p i - 1‖ := by
  have hn : ∀ k, ‖qread U p k‖ = 1 := qread_norm U p
  have h01 : ‖qread U p 0 * qread U p 1‖ = 1 := by rw [norm_mul, hn, hn, one_mul]
  have a := unit_mul_sub_one (b := qread U p 1) (hn 0)
  have b := unit_mul_sub_one (b := qread U p 2) h01
  have nn : ∀ i, 0 ≤ ‖qread U p i - 1‖ := fun i => norm_nonneg _
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [nn 0, nn 1, nn 2, nn 3]

/-- Each cyclic product is a conjugate of `fq` by a prefix of the reads. -/
theorem cycR_close (U : Config SUtwo n) (p : Face (Per n)) (j : Fin 4) :
    ‖cycR U p j - fq U p‖ ≤ 2 * ‖fq U p - 1‖ * ∑ i, ‖qread U p i - 1‖ := by
  have hn : ∀ k, ‖qread U p k‖ = 1 := qread_norm U p
  have hs : ∀ k, star (qread U p k) * qread U p k = 1 := fun k => star_mul_unit (hn k)
  obtain ⟨b3, b2, b1⟩ := qsum_bound U p
  have hpos : 0 ≤ 2 * ‖fq U p - 1‖ := by positivity
  have hS : 0 ≤ ∑ i, ‖qread U p i - 1‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  fin_cases j
  · simp only [cycR, fq]; simp
    positivity
  · show ‖cycR U p 1 - fq U p‖ ≤ _
    set g := qread U p 0
    have e : cycR U p 1 = star g * fq U p * g := by
      simp only [cycR, fq, g]
      rw [show star (qread U p 0) * (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) *
        qread U p 0 = (star (qread U p 0) * qread U p 0) * qread U p 1 * qread U p 2 * qread U p 3 *
          qread U p 0 by noncomm_ring, hs, one_mul]
      rfl
    rw [e]
    exact (conj_close (hn 0)).trans (mul_le_mul_of_nonneg_left b1 hpos)
  · show ‖cycR U p 2 - fq U p‖ ≤ _
    set g := qread U p 0 * qread U p 1
    have hg : ‖g‖ = 1 := by rw [norm_mul, hn, hn, one_mul]
    have e : cycR U p 2 = star g * fq U p * g := by
      simp only [cycR, fq, g, star_mul]
      rw [show star (qread U p 1) * star (qread U p 0) *
        (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) * (qread U p 0 * qread U p 1) =
        star (qread U p 1) * (star (qread U p 0) * qread U p 0) * qread U p 1 * qread U p 2 *
          qread U p 3 * qread U p 0 * qread U p 1 by noncomm_ring, hs, mul_one, hs, one_mul]
      rfl
    rw [e]
    exact (conj_close hg).trans (mul_le_mul_of_nonneg_left b2 hpos)
  · show ‖cycR U p 3 - fq U p‖ ≤ _
    set g := qread U p 0 * qread U p 1 * qread U p 2
    have hg : ‖g‖ = 1 := by rw [norm_mul, norm_mul, hn, hn, hn, one_mul, one_mul]
    have e : cycR U p 3 = star g * fq U p * g := by
      simp only [cycR, fq, g, star_mul]
      rw [show star (qread U p 2) * (star (qread U p 1) * star (qread U p 0)) *
        (qread U p 0 * qread U p 1 * qread U p 2 * qread U p 3) * (qread U p 0 * qread U p 1 * qread U p 2) =
        star (qread U p 2) * (star (qread U p 1) * ((star (qread U p 0) * qread U p 0) * qread U p 1)) *
          qread U p 2 * qread U p 3 * qread U p 0 * qread U p 1 * qread U p 2 by noncomm_ring,
        hs, one_mul, hs, mul_one, hs, one_mul]
      rfl
    rw [e]
    exact (conj_close hg).trans (mul_le_mul_of_nonneg_left b3 hpos)

/-- **Rotation bound**: `|Im_a h_{p,k} - Im_a fq_p| ≤ 2 ‖fq_p - 1‖ Σ_i ‖q_i - 1‖`. -/
theorem rot_bound (U : Config SUtwo n) (p : Face (Per n)) (k : Fin 4) (a : Fin 3) :
    |imL a (bhol U p k) - imL a (fq U p)| ≤ 2 * ‖fq U p - 1‖ * ∑ i, ‖qread U p i - 1‖ := by
  have hb : ‖bhol U p k - fq U p‖ ≤ 2 * ‖fq U p - 1‖ * ∑ i, ‖qread U p i - 1‖ := by
    unfold bhol; split_ifs
    · exact cycR_close U p _
    · exact cycR_close U p _
  refine le_trans ?_ hb
  rw [← map_sub]
  have h1 := im_sum_le (bhol U p k - fq U p)
  have h2 : imL a (bhol U p k - fq U p) ^ 2 ≤ ‖bhol U p k - fq U p‖ ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun a => imL a (bhol U p k - fq U p) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) h1
  exact (sq_le_sq.mp h2).trans_eq (abs_of_nonneg (norm_nonneg _))

end

end Foundations.Substitutions.WilsonTick.Orient
