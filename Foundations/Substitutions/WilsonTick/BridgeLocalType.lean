import Foundations.Substitutions.WilsonTick.TransferReplica
import Foundations.Substitutions.WilsonTick.GaugeSweep
import Foundations.Substitutions.WilsonTick.BlockCurv
import Foundations.Spectral.MatchedExchange

/-! The normalized boundary data of a threaded two-slab SU(2) bridge. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Quaternion
open Foundations.Substitutions.WilsonTick.Orient
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Spectral.MatchedExchange
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

/-- The endpoints written in the middle slice frame, then added. -/
def endSignal (X Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) (e : Tile a n) : ℍ[ℝ] :=
  (lift (repaint a X u⁻¹ e) : ℍ[ℝ]) + (lift (repaint a Z v e) : ℍ[ℝ])

private lemma connector_price (x y : SUtwo.El) :
    SUtwo.price (x * y⁻¹) = 1 - inner ℝ (lift y : ℍ[ℝ]) (lift x : ℍ[ℝ]) := by
  have he := price_Φ (lift (x * y⁻¹))
  rw [Φ_lift, lift_mul, lift_inv] at he
  rw [he, real_inner_comm (lift x : ℍ[ℝ]) (lift y : ℍ[ℝ]), Quaternion.inner_def]

lemma incoming_price (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n) (e : Tile a n) :
    SUtwo.price (connect a X Y u e) =
      SUtwo.price (repaint a X u⁻¹ e * (Y e)⁻¹) := by
  have he : (u e.1)⁻¹ * connect a X Y u e * ((u e.1)⁻¹)⁻¹ =
      repaint a X u⁻¹ e * (Y e)⁻¹ := by
    simp only [connect, repaint, Pi.inv_apply, inv_inv]
    group
  rw [← he, SUtwo.price_conj]

lemma outgoing_price (Y Z : Leaf SUtwo a n) (v : Thread SUtwo a n) (e : Tile a n) :
    SUtwo.price (connect a Y Z v e) =
      SUtwo.price (Y e * (repaint a Z v e)⁻¹) := by
  unfold connect repaint
  congr 1
  group

theorem threaded_transition_signal (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    transition a X Y u + transition a Y Z v =
      2 * Fintype.card (Tile a n) -
        ∑ e, inner ℝ (lift (Y e) : ℍ[ℝ]) (endSignal X Z u v e) := by
  unfold transition
  rw [← Finset.sum_add_distrib]
  have e (i : Tile a n) :
      SUtwo.price (connect a X Y u i) + SUtwo.price (connect a Y Z v i) =
        2 - inner ℝ (lift (Y i) : ℍ[ℝ]) (endSignal X Z u v i) := by
    rw [incoming_price, outgoing_price, connector_price, connector_price,
      real_inner_comm (lift (Y i) : ℍ[ℝ]) (lift (repaint a Z v i) : ℍ[ℝ]), endSignal, inner_add_right]
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  simp [mul_comm]

/-- The part of the log density that depends on the middle leaf. -/
def middleScore (β : ℝ) (s : Tile a n → ℍ[ℝ]) (Y : Leaf SUtwo a n) : ℝ :=
  -β * potential a Y + β * ∑ e, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e)

def repaintSignal (s : Tile a n → ℍ[ℝ]) (g : Thread SUtwo a n) (e : Tile a n) : ℍ[ℝ] :=
  (lift (g e.1) : ℍ[ℝ]) * s e * star (lift (g (forward a e.1 e.2)) : ℍ[ℝ])

/-- Frames act on the score and the child together. The normalized type
retains this matching of the two frames. -/
theorem middle_score_repaint (β : ℝ) (s : Tile a n → ℍ[ℝ]) (Y : Leaf SUtwo a n)
    (g : Thread SUtwo a n) :
    middleScore β (repaintSignal s g) (repaint a Y g) = middleScore β s Y := by
  unfold middleScore
  rw [cost_same]
  congr 2
  apply Finset.sum_congr rfl
  intro e _
  let l : ℍ[ℝ] := lift (g e.1)
  let r : ℍ[ℝ] := star (lift (g (forward a e.1 e.2)) : ℍ[ℝ])
  have hl : ‖l‖ = 1 := lift_norm _
  have hr : ‖r‖ = 1 := by unfold r; rw [norm_star, lift_norm]
  let iso := (Sphere.mulLeftIso l hl).trans (Sphere.mulRightIso r hr)
  have eY : (lift (repaint a Y g e) : ℍ[ℝ]) = iso (lift (Y e) : ℍ[ℝ]) := by
    unfold repaint
    rw [lift_mul, lift_mul, lift_inv]
    rfl
  have es : repaintSignal s g e = iso (s e) := rfl
  rw [eY, es, iso.inner_map_map]

/-- The remaining factor knows only the endpoints, including their spatial
half weights. -/
theorem threaded_middle_factor (β : ℝ) (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    Slice.weight a β X Y u * Slice.weight a β Y Z v =
      (evenPart a β X * evenPart a β Z *
        Real.exp (-β * (2 * Fintype.card (Tile a n)))) *
      Real.exp (middleScore β (endSignal X Z u v) Y) := by
  rw [heat_bridge_thread_weight]
  have e : Real.exp (-β * (potential a Y + transition a X Y u + transition a Y Z v)) =
      Real.exp (-β * (2 * Fintype.card (Tile a n))) * Real.exp (middleScore β (endSignal X Z u v) Y) := by
    rw [← Real.exp_add]
    congr 1
    have hh := threaded_transition_signal X Y Z u v
    unfold middleScore
    linarith only [congrArg (fun r : ℝ => -β * r) hh]
  rw [e]
  ring

/-- The exact normalized law given the outer leaves and temporal threads. -/
def threadedMiddle (β : ℝ) (X Z : Leaf SUtwo a n) (u v : Thread SUtwo a n)
    (Y : Leaf SUtwo a n) : ℝ :=
  (Slice.weight a β X Y u * Slice.weight a β Y Z v) /
    ∫ W, Slice.weight a β X W u * Slice.weight a β W Z v ∂trans n SUtwo a

theorem threaded_middle_normalized (β : ℝ) (X Y Z : Leaf SUtwo a n) (u v : Thread SUtwo a n) :
    threadedMiddle β X Z u v Y =
      normalized (trans n SUtwo a) (middleScore β (endSignal X Z u v)) Y := by
  unfold threadedMiddle normalized
  simp_rw [threaded_middle_factor]
  rw [integral_const_mul, mul_div_mul_left _ _ (by unfold evenPart; positivity)]

/-- The bridge type used for a match is the transported sum, independent
of the individual choices of the two endpoint leaves. -/
theorem same_end_signal_match (β : ℝ) (X Z X' Z' : Leaf SUtwo a n)
    (u v u' v' : Thread SUtwo a n)
    (same : endSignal X Z u v = endSignal X' Z' u' v') :
    threadedMiddle β X Z u v = threadedMiddle β X' Z' u' v' := by
  funext Y
  rw [threaded_middle_normalized, threaded_middle_normalized, same]

lemma middle_score_cont (β : ℝ) (s : Tile a n → ℍ[ℝ]) :
    Continuous (middleScore β s) := by
  have hc : Continuous (potential a : Leaf SUtwo a n → ℝ) := by
    unfold potential
    exact continuous_finsetSum _ fun _ _ => SUtwo.continuous_price.comp (small_con _ _)
  have hq (e : Tile a n) : Continuous fun Y : Leaf SUtwo a n => (lift (Y e) : ℍ[ℝ]) :=
    (continuous_subtype_val.comp lift_cont).comp (continuous_apply e)
  exact (continuous_const.mul hc).add (continuous_const.mul
    (continuous_finsetSum _ fun e _ => (hq e).inner continuous_const))

private lemma middle_score_integrable (β : ℝ) (s : Tile a n → ℍ[ℝ]) :
    Integrable (fun Y => Real.exp (middleScore β s Y)) (trans n SUtwo a) :=
  (Real.continuous_exp.comp (middle_score_cont β s)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma middle_partition_pos (β : ℝ) (s : Tile a n → ℍ[ℝ]) :
    0 < ∫ Y, Real.exp (middleScore β s Y) ∂trans n SUtwo a := by
  apply (integral_pos_iff_support_of_nonneg (fun Y => (Real.exp_pos _).le)
    (middle_score_integrable β s)).mpr
  have he : Function.support (fun Y => Real.exp (middleScore β s Y)) = Set.univ :=
    Set.eq_univ_of_forall fun Y => (Real.exp_pos _).ne'
  simp [he]

private lemma middle_score_difference (β : ℝ) (s t : Tile a n → ℍ[ℝ]) (Y : Leaf SUtwo a n) :
    middleScore β s Y - middleScore β t Y =
      β * ∑ e, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e - t e) := by
  unfold middleScore
  simp only [inner_sub_right, Finset.sum_sub_distrib]
  ring

/-- The transported sum is a complete normalized bridge type, rather
than just a sufficient datum for a selected test function. -/
theorem middle_signal_injective {β : ℝ} (hβ : 0 < β) :
    Function.Injective (fun s : Tile a n → ℍ[ℝ] => normalized (trans n SUtwo a) (middleScore β s)) := by
  classical
  intro s t h
  let Zs := ∫ Y, Real.exp (middleScore β s Y) ∂trans n SUtwo a
  let Zt := ∫ Y, Real.exp (middleScore β t Y) ∂trans n SUtwo a
  have hzs : 0 < Zs := middle_partition_pos β s
  have hzt : 0 < Zt := middle_partition_pos β t
  have hs (Y : Leaf SUtwo a n) :
      β * ∑ e, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e - t e) = Real.log Zs - Real.log Zt := by
    have he := congrFun h Y
    change Real.exp (middleScore β s Y) / Zs = Real.exp (middleScore β t Y) / Zt at he
    have hh := congrArg Real.log ((div_eq_div_iff hzs.ne' hzt.ne').mp he)
    rw [Real.log_mul (Real.exp_pos _).ne' hzt.ne',
      Real.log_mul (Real.exp_pos _).ne' hzs.ne', Real.log_exp, Real.log_exp] at hh
    rw [← middle_score_difference]
    linarith only [hh]
  funext e
  by_contra he
  let d := s e - t e
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let q : S3 := ⟨‖d‖⁻¹ • d, by
    rw [S3, Metric.mem_sphere, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_cancel₀ hd.ne']⟩
  let q' : S3 := ⟨-(q : ℍ[ℝ]), by
    change -(q : ℍ[ℝ]) ∈ Metric.sphere (0 : ℍ[ℝ]) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_neg, unit_of q]⟩
  let zeroLeaf : Leaf SUtwo a n := fun _ => 1
  let Y := Function.update zeroLeaf e (Φ q)
  let Y' := Function.update zeroLeaf e (Φ q')
  have hsum : (∑ j, (inner ℝ (lift (Y j) : ℍ[ℝ]) (s j - t j) -
      inner ℝ (lift (Y' j) : ℍ[ℝ]) (s j - t j))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h₀ := hs Y
    have h₁ := hs Y'
    exact (mul_right_inj' hβ.ne').mp (by linarith only [h₀,h₁])
  have hpos : inner ℝ (q : ℍ[ℝ]) d = ‖d‖ := by
    change inner ℝ (‖d‖⁻¹ • d) d = ‖d‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  rw [Finset.sum_eq_single e] at hsum
  · change inner ℝ (lift (Y e) : ℍ[ℝ]) d - inner ℝ (lift (Y' e) : ℍ[ℝ]) d = 0 at hsum
    have hY : Y e = Φ q := Function.update_self _ _ _
    have hY' : Y' e = Φ q' := Function.update_self _ _ _
    rw [hY, hY', lift_Φ, lift_Φ] at hsum
    change inner ℝ (q : ℍ[ℝ]) d - inner ℝ (-(q : ℍ[ℝ])) d = 0 at hsum
    rw [inner_neg_left, hpos] at hsum
    linarith only [hd, hsum]
  · intro j _ hj
    have hj' : Y j = Y' j := by
      dsimp [Y, Y']
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [hj', sub_self]
  · simp

/-- Numeric matching of complete bridge types. The common child mass is
controlled by the score discrepancy, before drawing the child. -/
theorem nearby_end_signal_match {β d : ℝ} (hβ : 0 ≤ β) (s t : Tile a n → ℍ[ℝ])
    (hd : β * ∑ e, ‖s e - t e‖ ≤ d) (Y : Leaf SUtwo a n) :
    Real.exp (-2 * d) * normalized (trans n SUtwo a) (middleScore β s) Y ≤
      min (normalized (trans n SUtwo a) (middleScore β s) Y)
        (normalized (trans n SUtwo a) (middleScore β t) Y) := by
  refine normalized_match_lower _ _ _ d (middle_score_integrable β s) (middle_score_integrable β t)
    (middle_partition_pos β s) (middle_partition_pos β t) ?_ Y
  intro Z
  rw [middle_score_difference, abs_mul, abs_of_nonneg hβ]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hβ).trans hd
  apply Finset.sum_le_sum
  intro e _
  simpa only [lift_norm, one_mul] using abs_real_inner_le_norm (lift (Z e) : ℍ[ℝ]) (s e - t e)

def terminalBudget (Y W : Leaf SUtwo a n) : ℝ :=
  |potential a Y - potential a W| / 2 +
    ∑ e, ‖(lift (Y e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖

private lemma transition_terminal_bound (X Y W : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    |transition a X Y u - transition a X W u| ≤
      ∑ e, ‖(lift (Y e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ := by
  unfold transition
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [incoming_price, incoming_price, connector_price, connector_price]
  have he :
      (1 - inner ℝ (lift (Y e) : ℍ[ℝ]) (lift (repaint a X u⁻¹ e) : ℍ[ℝ])) -
          (1 - inner ℝ (lift (W e) : ℍ[ℝ]) (lift (repaint a X u⁻¹ e) : ℍ[ℝ])) =
      -inner ℝ ((lift (Y e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])) (lift (repaint a X u⁻¹ e) : ℍ[ℝ]) := by
    rw [inner_sub_left]
    ring
  rw [he, abs_neg]
  simpa only [lift_norm, mul_one] using
    abs_real_inner_le_norm ((lift (Y e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))
      (lift (repaint a X u⁻¹ e) : ℍ[ℝ])

private lemma log_weight (β : ℝ) (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    Real.log (Slice.weight a β X Y u) =
      -β * potential a X / 2 - β * transition a X Y u - β * potential a Y / 2 := by
  unfold Slice.weight evenPart
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp]
  ring

/-- The modulus of the last slab is independent of the incoming profile
and all the data accumulated by a long prefix. -/
theorem terminal_weight_modulus {β : ℝ} (hβ : 0 ≤ β) (X Y W : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    |Real.log (Slice.weight a β X Y u) - Real.log (Slice.weight a β X W u)| ≤
      β * terminalBudget Y W := by
  rw [log_weight, log_weight]
  have e :
      (-β * potential a X / 2 - β * transition a X Y u - β * potential a Y / 2) -
          (-β * potential a X / 2 - β * transition a X W u - β * potential a W / 2) =
      -β * ((transition a X Y u - transition a X W u) +
        (potential a Y - potential a W) / 2) := by ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg hβ, terminalBudget]
  apply mul_le_mul_of_nonneg_left _ hβ
  calc
    _ ≤ |transition a X Y u - transition a X W u| +
        |(potential a Y - potential a W) / 2| := abs_add_le _ _
    _ ≤ (∑ e, ‖(lift (Y e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖) +
        |potential a Y - potential a W| / 2 := by
      apply add_le_add (transition_terminal_bound X Y W u)
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = _ := add_comm ..

/-- Arbitrary positive prefix data can be integrated without widening
the terminal ratio bound. This is independent of the prefix length. -/
theorem positive_prefix_preserves_modulus {β : ℝ} (hβ : 0 ≤ β) (Y W : Leaf SUtwo a n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → Leaf SUtwo a n) (u : Ω → Thread SUtwo a n)
    (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hY : Integrable (fun x => g x * Slice.weight a β (X x) Y (u x)) μ)
    (hW : Integrable (fun x => g x * Slice.weight a β (X x) W (u x)) μ) :
    (∫ x, g x * Slice.weight a β (X x) Y (u x) ∂μ) ≤
      Real.exp (β * terminalBudget Y W) * ∫ x, g x * Slice.weight a β (X x) W (u x) ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono hY (hW.const_mul _)
  intro x
  have h := (abs_le.mp (terminal_weight_modulus hβ (X x) Y W (u x))).2
  have hpoint : Slice.weight a β (X x) Y (u x) ≤
      Real.exp (β * terminalBudget Y W) * Slice.weight a β (X x) W (u x) := by
    have hh : Real.log (Slice.weight a β (X x) Y (u x)) ≤
        β * terminalBudget Y W + Real.log (Slice.weight a β (X x) W (u x)) := by linarith only [h]
    have he := Real.exp_le_exp.mpr hh
    rwa [Real.exp_log (weight_pos a β (X x) Y (u x)), Real.exp_add,
      Real.exp_log (weight_pos a β (X x) W (u x))] at he
  have hp := mul_le_mul_of_nonneg_left hpoint (hg x)
  exact hp.trans_eq (by ring)

end

end Foundations.Substitutions.WilsonTick
