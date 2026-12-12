import Foundations.Substitutions.WilsonTick.SmoothMode

/-! The paired-block coupling in terms of the block's own link disagreements.

`GaugeFree.pair_kernel_free` bounds the coupled update at `e` by `J_re² + Σ_a J_a²`. Here these are
bounded by the disagreements of the two replicas on the links that are *not* in the common exterior,
plus the second-order fluctuation remainders.

* `comp_diff`: `|A^a_l - A'^a_l| ≤ dlink(l)/√2`; `comp_ext`: `≤ dl(l)`, where `dl = 0` on the common
  exterior `Ext` (`U = U'` there) and `dl = dlink/√2` elsewhere.
* `center_abs`: `D_e |center(h)_e| ≤ D_e |h_e| + Σ_{p ∋ e} Σ_k |h(link p k)|` (grouped signed
  coefficients `σ_e σ_k = ±1`).
* `Jc_ext`: `|J_a| ≤ (D_e dl(e) + Σ_{p ∋ e} Σ_k dl(link p k) + Σ r₃ + Σ r₃' + ‖s - s'‖) / ‖s‖`.
* `Jre_ext`: `|J_re| ≤ (½ (Σ‖x‖² + Σ‖x'‖²) + Σ r₃ + Σ r₃' + ‖s - s'‖) / ‖s‖`.
* `pair_kernel_ext`: the coupled actual conditional update on the paired block with common exterior,
  with `β Σ_l dlink²` controlled by `β Σ_{l ≠ e} dlink² + 2 [(1 + 2d) β (b_re² + 3 b_im²) + radial]`,
  where `b_re`, `b_im` are the explicit bounds above.
-/

namespace Foundations.Substitutions.WilsonTick.Orient

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Substitutions.WilsonTick.Radial (K)
open scoped Real Matrix.Norms.Frobenius

noncomputable section

set_option autoImplicit false

variable {n : Side}

lemma lift_dist (U U' : Config SUtwo n) (l : Edge (Site n)) :
    ‖(lift (U l) : ℍ[ℝ]) - lift (U' l)‖ = dlink U U' l / √2 := by
  have h : dlink U U' l = √2 * ‖(lift (U l) : ℍ[ℝ]) - lift (U' l)‖ := by
    unfold dlink; rw [mat_lift, mat_lift]; exact SU2.φ_dist _ _
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

lemma comp_diff (U U' : Config SUtwo n) (a : Fin 3) (l : Edge (Site n)) :
    |comp U a l - comp U' a l| ≤ dlink U U' l / √2 := by
  rw [comp_imL, comp_imL, ← map_sub, ← lift_dist]
  exact imL_le a _

open Classical in
/-- Disagreement outside the common exterior. -/
def dl (U U' : Config SUtwo n) (Ext : Set (Edge (Site n))) (l : Edge (Site n)) : ℝ :=
  if l ∈ Ext then 0 else dlink U U' l / √2

lemma dl_nonneg (U U' : Config SUtwo n) (Ext : Set (Edge (Site n))) (l : Edge (Site n)) :
    0 ≤ dl U U' Ext l := by
  unfold dl; split_ifs
  · rfl
  · exact div_nonneg (norm_nonneg _) (by positivity)

lemma comp_ext (U U' : Config SUtwo n) (Ext : Set (Edge (Site n))) (hExt : ∀ l ∈ Ext, U l = U' l)
    (a : Fin 3) (l : Edge (Site n)) : |comp U a l - comp U' a l| ≤ dl U U' Ext l := by
  classical
  unfold dl
  split_ifs with h
  · rw [comp_imL, comp_imL, hExt l h]; simp
  · exact comp_diff U U' a l

/-- **Grouped signed coefficients, in absolute value**. -/
theorem center_abs (hn : 2 ≤ (n : ℕ)) (h : Edge (Site n) → ℝ) (e : Edge (Site n)) :
    D e * |center h e| ≤ D e * |h e| + ∑ p ∈ through e, ∑ k, |h (flink p k)| := by
  have hD : 0 < D e := by
    rw [D_through hn]; exact_mod_cast (through_nonempty e).card_pos
  have hc := center_local hn h e hD.ne'
  rw [← abs_of_pos hD, ← abs_mul, hc, abs_of_pos hD]
  refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos hD]) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 : |sgn p (pos e p)| = 1 := by unfold sgn; split_ifs <;> norm_num
  have h2 : |sgn p k| = 1 := by unfold sgn; split_ifs <;> norm_num
  rw [h1, h2]; ring_nf; rfl

lemma imL_cq_le (U : Config SUtwo n) (e : Edge (Site n)) (a : Fin 3) : |imL a (cq e U)| ≤ 1 := by
  refine (imL_le a _).trans ?_
  by_cases hs : sq U e = 0
  · simp [cq, hs]
  · rw [cq_norm e U hs]

lemma reL_cq_le (U : Config SUtwo n) (e : Edge (Site n)) : |reL (cq e U)| ≤ 1 := by
  rw [reL_apply]
  refine (re_le _).trans ?_
  by_cases hs : sq U e = 0
  · simp [cq, hs]
  · rw [cq_norm e U hs]

/-- The interior signed-center bound. -/
def bJ (U U' : Config SUtwo n) (Ext : Set (Edge (Site n))) (e : Edge (Site n)) : ℝ :=
  (D e * dl U U' Ext e + ∑ p ∈ through e, ∑ k, dl U U' Ext (flink p k) +
    ∑ p ∈ through e, r3 U p (pos e p) + ∑ p ∈ through e, r3 U' p (pos e p) + ‖sq U e - sq U' e‖) /
    ‖sq U e‖

/-- **Imaginary components with the common exterior**. -/
theorem Jc_ext (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (Ext : Set (Edge (Site n)))
    (hExt : ∀ l ∈ Ext, U l = U' l) (e : Edge (Site n)) (a : Fin 3) (hs : 0 < ‖sq U e‖) :
    |Jc U U' e a| ≤ bJ U U' Ext e := by
  have hD0 : 0 ≤ D e := by rw [D_through hn]; positivity
  refine (Jc_bound U U' e a hs hD0).trans ?_
  unfold bJ
  apply div_le_div_of_nonneg_right _ hs.le
  have hc := center_abs hn (comp U a - comp U' a) e
  have h1 : D e * |(comp U a - comp U' a) e| ≤ D e * dl U U' Ext e :=
    mul_le_mul_of_nonneg_left (comp_ext U U' Ext hExt a e) hD0
  have h2 : ∑ p ∈ through e, ∑ k, |(comp U a - comp U' a) (flink p k)| ≤
      ∑ p ∈ through e, ∑ k, dl U U' Ext (flink p k) :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => comp_ext U U' Ext hExt a _
  have h3 : |‖sq U e‖ - ‖sq U' e‖| * |imL a (cq e U')| ≤ ‖sq U e - sq U' e‖ := by
    have := abs_norm_sub_norm_le (sq U e) (sq U' e)
    have := imL_cq_le U' e a
    nlinarith [abs_nonneg (‖sq U e‖ - ‖sq U' e‖), abs_nonneg (imL a (cq e U'))]
  linarith

lemma rre_abs (U : Config SUtwo n) (e : Edge (Site n)) :
    |rre U e| ≤ ∑ p ∈ through e, r3 U p (pos e p) := by
  unfold rre
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [reL_apply]; exact (re_le _).trans (R3_le U p _)

lemma sq2_nonneg (U : Config SUtwo n) (e : Edge (Site n)) : 0 ≤ sq2 U e :=
  Finset.sum_nonneg fun p _ => by positivity

/-- The real-part bound. -/
def bR (U U' : Config SUtwo n) (e : Edge (Site n)) : ℝ :=
  ((1 / 2) * (sq2 U e + sq2 U' e) + ∑ p ∈ through e, r3 U p (pos e p) +
    ∑ p ∈ through e, r3 U' p (pos e p) + ‖sq U e - sq U' e‖) / ‖sq U e‖

/-- **Real part: second order**. -/
theorem Jre_ext (U U' : Config SUtwo n) (e : Edge (Site n)) (hs : 0 < ‖sq U e‖) :
    |Jre U U' e| ≤ bR U U' e := by
  unfold Jre bR
  rw [abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have h1 := rre_abs U e
  have h2 := rre_abs U' e
  have h3 : |‖sq U e‖ - ‖sq U' e‖| * |reL (cq e U')| ≤ ‖sq U e - sq U' e‖ := by
    have := abs_norm_sub_norm_le (sq U e) (sq U' e)
    have := reL_cq_le U' e
    nlinarith [abs_nonneg (‖sq U e‖ - ‖sq U' e‖), abs_nonneg (reL (cq e U'))]
  have h4 : |-(1 / 2) * (sq2 U e - sq2 U' e)| ≤ (1 / 2) * (sq2 U e + sq2 U' e) := by
    have := sq2_nonneg U e; have := sq2_nonneg U' e
    rw [abs_le]; constructor <;> linarith
  calc |-(1 / 2) * (sq2 U e - sq2 U' e) + (rre U e - rre U' e) -
        (‖sq U e‖ - ‖sq U' e‖) * reL (cq e U')|
      ≤ |-(1 / 2) * (sq2 U e - sq2 U' e)| + |rre U e| + |rre U' e| +
          |(‖sq U e‖ - ‖sq U' e‖) * reL (cq e U')| := by
        have := abs_sub (-(1 / 2) * (sq2 U e - sq2 U' e) + (rre U e - rre U' e))
          ((‖sq U e‖ - ‖sq U' e‖) * reL (cq e U'))
        have := abs_add_le (-(1 / 2) * (sq2 U e - sq2 U' e)) (rre U e - rre U' e)
        have := abs_sub (rre U e) (rre U' e)
        linarith
    _ ≤ _ := by
        have h3' : |(‖sq U e‖ - ‖sq U' e‖) * reL (cq e U')| ≤ ‖sq U e - sq U' e‖ := by
          rw [abs_mul]; exact h3
        linarith

/-- **Coupled update on the paired block with common exterior**, in terms of the interior
disagreements and second-order fluctuation remainders. -/
theorem pair_kernel_ext (hn : 2 ≤ (n : ℕ)) (U U' : Config SUtwo n) (Ext : Set (Edge (Site n)))
    (hExt : ∀ l ∈ Ext, U l = U' l) (e : Edge (Site n)) {β θ : ℝ} (hβ : 0 < β) (hθ : 0 < θ)
    (hβθ : 1 ≤ β * θ) (hs : θ ≤ ‖sq U e‖) (hs' : θ ≤ ‖sq U' e‖) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Γ : Measure (Config SUtwo n × Config SUtwo n),
      Γ.map Prod.fst = condK β U e (norm_pos_iff.mp (by linarith)) ∧
      Γ.map Prod.snd = condK β U' e (norm_pos_iff.mp (by linarith)) ∧
      ∫⁻ q, ENNReal.ofReal (β * ∑ l, dlink q.1 q.2 l ^ 2) ∂Γ ≤
        ENNReal.ofReal (β * ∑ l ∈ univ.erase e, dlink U U' l ^ 2 +
          2 * (β * (bR U U' e ^ 2 + 3 * bJ U U' Ext e ^ 2) *
              (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) +
            12 / θ * (t * (8 * K * ‖sq U e - sq U' e‖ / θ) + (2 + t) * Real.exp (-(t / 2)) * K))) := by
  have hs0 : 0 < ‖sq U e‖ := by linarith
  obtain ⟨Γ, h1, h2, h3⟩ := pair_kernel_free hn U U' e hβ hθ hβθ hs hs' ht
  refine ⟨Γ, h1, h2, h3.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hR := Jre_ext U U' e hs0
  have hJ : ∀ a, |Jc U U' e a| ≤ bJ U U' Ext e := fun a => Jc_ext hn U U' Ext hExt e a hs0
  have hR2 : Jre U U' e ^ 2 ≤ bR U U' e ^ 2 := by
    rw [← sq_abs (Jre U U' e)]
    exact pow_le_pow_left₀ (abs_nonneg _) hR 2
  have hJ2 : ∑ a : Fin 3, Jc U U' e a ^ 2 ≤ 3 * bJ U U' Ext e ^ 2 := by
    have : ∀ a : Fin 3, Jc U U' e a ^ 2 ≤ bJ U U' Ext e ^ 2 := fun a => by
      rw [← sq_abs (Jc U U' e a)]
      have hb : 0 ≤ bJ U U' Ext e := (abs_nonneg _).trans (hJ a)
      exact pow_le_pow_left₀ (abs_nonneg _) (hJ a) 2
    calc ∑ a : Fin 3, Jc U U' e a ^ 2 ≤ ∑ _a : Fin 3, bJ U U' Ext e ^ 2 := Finset.sum_le_sum fun a _ => this a
      _ = 3 * bJ U U' Ext e ^ 2 := by simp
  have hK : 16 ≤ K := K_ge
  have h8 : 0 ≤ 8 * K * ‖sq U e - sq U' e‖ / θ :=
    div_nonneg (mul_nonneg (by linarith) (norm_nonneg _)) hθ.le
  have hfac : 0 ≤ β * (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) := mul_nonneg hβ.le (by linarith)
  have key : β * (Jre U U' e ^ 2 + ∑ a : Fin 3, Jc U U' e a ^ 2) *
      (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) ≤
      β * (bR U U' e ^ 2 + 3 * bJ U U' Ext e ^ 2) * (1 + 2 * (8 * K * ‖sq U e - sq U' e‖ / θ)) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hR2 hJ2) hfac
    linarith
  linarith

end

end Foundations.Substitutions.WilsonTick.Orient
