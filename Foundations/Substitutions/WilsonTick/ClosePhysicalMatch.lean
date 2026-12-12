import Foundations.Substitutions.WilsonTick.BridgeReroot
import Foundations.Substitutions.WilsonTick.BridgeCloseness

/-! A close input edit has a common child in the physical Wilson row. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Finset YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Quaternion Doeblin
open Foundations.Substitutions.WilsonTick.Orient
open Foundations.Substitutions.WilsonTick.Bridge
open Foundations.Spectral.MatchedExchange
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

def sourceDiscrepancy (X W : Leaf SUtwo a n) : ℝ :=
  ∑ e, ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖

private lemma source_transition_bound (X W Y : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    |transition a X Y u - transition a W Y u| ≤ sourceDiscrepancy X W := by
  unfold transition sourceDiscrepancy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [outgoing_price, outgoing_price]
  let A := (lift (repaint a Y u e) : ℍ[ℝ])
  have e1 (z : SUtwo.El) : SUtwo.price (z * (repaint a Y u e)⁻¹) =
      1 - inner ℝ A (lift z : ℍ[ℝ]) := by
    have h := price_Φ (lift (z * (repaint a Y u e)⁻¹))
    rw [Φ_lift, lift_mul, lift_inv] at h
    rw [h, real_inner_comm (lift z : ℍ[ℝ]) A, Quaternion.inner_def]
  rw [e1, e1]
  have ex : (1 - inner ℝ A (lift (X e) : ℍ[ℝ])) - (1 - inner ℝ A (lift (W e) : ℍ[ℝ])) =
      -inner ℝ A ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])) := by
    rw [inner_sub_right]
    ring
  rw [ex, abs_neg]
  have hn : ‖A‖ = 1 := lift_norm _
  simpa only [hn, one_mul] using abs_real_inner_le_norm A
    ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))

private def strip (β : ℝ) (X Y : Leaf SUtwo a n) : ℝ := heatR a β X Y / evenPart a β X

private lemma strip_ratio {β : ℝ} (hβ : 0 ≤ β) (X W Y : Leaf SUtwo a n) :
    strip β X Y ≤ Real.exp (β * sourceDiscrepancy X W) * strip β W Y := by
  have sw (V : Leaf SUtwo a n) (u : Thread SUtwo a n) :
      Slice.weight a β V Y u / evenPart a β V =
        Real.exp (-β * transition a V Y u) * evenPart a β Y := by
    unfold Slice.weight
    rw [mul_assoc, mul_div_cancel_left₀ _ (by unfold evenPart; positivity)]
  have e (V : Leaf SUtwo a n) :
      strip β V Y = ∫ u, Real.exp (-β * transition a V Y u) * evenPart a β Y ∂threads n SUtwo a := by
    unfold strip heatR
    rw [← integral_div]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (sw V)
  rw [e, e, ← integral_const_mul]
  have hc (V : Leaf SUtwo a n) :
      Integrable (fun u : Thread SUtwo a n => Real.exp (-β * transition a V Y u) * evenPart a β Y)
        (threads n SUtwo a) :=
    ((weight_integrable a β V Y).div_const (evenPart a β V)).congr (Filter.Eventually.of_forall (sw V))
  refine integral_mono (hc X) ((hc W).const_mul _) ?_
  intro u
  have hd := (abs_le.mp (source_transition_bound X W Y u)).1
  have hg : Real.exp (-β * transition a X Y u) ≤
      Real.exp (β * sourceDiscrepancy X W) * Real.exp (-β * transition a W Y u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hd hβ]
  change _ ≤ Real.exp (β * sourceDiscrepancy X W) *
    (Real.exp (-β * transition a W Y u) * evenPart a β Y)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hg (by unfold evenPart; positivity)

/-- The common physical child supplied by a close input move. The input
half potential cancels in normalization, so only the link discrepancy enters. -/
theorem physical_close_match {β : ℝ} (hβ : 0 ≤ β) (X W Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    Real.exp (-2 * (β * sourceDiscrepancy X W)) * rowDensity μ k h X Y ≤
      min (rowDensity μ k h X Y) (rowDensity μ k h W Y) := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have hh : Ground μ k l h := heat_ground hβ
  let b (V y : Leaf SUtwo a n) := strip β V y * h y
  have bpos (V y : Leaf SUtwo a n) : 0 < b V y := by
    unfold b strip
    exact mul_pos (div_pos ((Real.exp_pos _).trans_le (heatR_low hβ V y)) (by unfold evenPart; positivity))
      (hh.weight.pos y)
  have hb (V : Leaf SUtwo a n) : Integrable (b V) μ := by
    have h₁ := (((slab_bounds hβ).row_bm V).mul hh.bm).int (μ := μ)
    exact (h₁.div_const (evenPart a β V)).congr (Filter.Eventually.of_forall fun y => by
      unfold b strip
      rw [div_mul_eq_mul_div])
  have nb (V : Leaf SUtwo a n) : ∫ y, b V y ∂μ = op μ k h V / evenPart a β V := by
    unfold b strip op
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div]
  have np (V : Leaf SUtwo a n) : 0 < ∫ y, b V y ∂μ := by
    rw [nb, hh.eigen]
    exact div_pos (mul_pos hh.lam_pos (hh.weight.pos V)) (by unfold evenPart; positivity)
  have row (V : Leaf SUtwo a n) :
      normalized μ (fun y => Real.log (b V y)) Y = rowDensity μ k h V Y := by
    unfold normalized rowDensity
    simp_rw [Real.exp_log (bpos _ _), nb]
    unfold b strip
    change ((k V Y / evenPart a β V) * h Y) / (op μ k h V / evenPart a β V) =
      k V Y * h Y / op μ k h V
    have hc : 0 < evenPart a β V := by unfold evenPart; positivity
    have hd := (slab_bounds hβ).op_pos (μ := μ) hh.weight V
    field_simp [hc.ne', hd.ne']
  have log_le (V V' y : Leaf SUtwo a n) :
      Real.log (b V y) - Real.log (b V' y) ≤ β * sourceDiscrepancy V V' := by
    have he : b V y ≤ Real.exp (β * sourceDiscrepancy V V') * b V' y := by
      unfold b
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (strip_ratio hβ V V' y) (hh.weight.pos y).le
    have he' := Real.log_le_log (bpos V y) he
    rw [Real.log_mul (Real.exp_pos _).ne' (bpos _ _).ne', Real.log_exp] at he'
    linarith only [he']
  have bound (y : Leaf SUtwo a n) :
      |Real.log (b X y) - Real.log (b W y)| ≤ β * sourceDiscrepancy X W := by
    have he : sourceDiscrepancy W X = sourceDiscrepancy X W := by
      unfold sourceDiscrepancy
      exact Finset.sum_congr rfl fun i _ => norm_sub_rev _ _
    have hr := log_le W X y
    rw [he] at hr
    exact abs_le.mpr ⟨by linarith only [hr], log_le X W y⟩
  have m := normalized_match_lower μ (fun y => Real.log (b X y)) (fun y => Real.log (b W y))
    (β * sourceDiscrepancy X W)
    (by simpa only [Real.exp_log (bpos _ _)] using hb X)
    (by simpa only [Real.exp_log (bpos _ _)] using hb W)
    (by simpa only [Real.exp_log (bpos _ _)] using np X)
    (by simpa only [Real.exp_log (bpos _ _)] using np W) bound Y
  simpa only [row] using m

/-- A single close source link gives a volume- and coupling-independent
common mass in the *complete* physical child rows. -/
theorem physical_one_close_link_mass {β : ℝ} (hβ : 0 ≤ β) (X W : Leaf SUtwo a n) (e : Tile a n)
    (same : ∀ d, d ≠ e → X d = W d)
    (close : ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ ≤ 1 / (1 + β)) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    Real.exp (-2) ≤ ∫ Y, min (rowDensity μ k h X Y) (rowDensity μ k h W Y) ∂μ := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  have hh : Ground μ k (lam μ k) h := heat_ground hβ
  have es : sourceDiscrepancy X W = ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ := by
    unfold sourceDiscrepancy
    apply Finset.sum_eq_single e
    · intro d _ hd
      rw [same d hd, sub_self, norm_zero]
    · simp
  have hd : β * sourceDiscrepancy X W ≤ 1 := by
    rw [es]
    refine (mul_le_mul_of_nonneg_left close hβ).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have er : Real.exp (-2) ≤ Real.exp (-2 * (β * sourceDiscrepancy X W)) :=
    Real.exp_le_exp.mpr (by linarith)
  have point (Y : Leaf SUtwo a n) :
      Real.exp (-2) * rowDensity μ k h X Y ≤ min (rowDensity μ k h X Y) (rowDensity μ k h W Y) :=
    (mul_le_mul_of_nonneg_right er ((slab_bounds hβ).rowDensity_nonneg (μ := μ) hh.weight X Y)).trans
      (physical_close_match hβ X W Y)
  have hX := ((slab_bounds hβ).rowDensity_bm (μ := μ) hh.bm X).int (μ := μ)
  have hW := ((slab_bounds hβ).rowDensity_bm (μ := μ) hh.bm W).int (μ := μ)
  change Real.exp (-2) ≤ ∫ Y, min (rowDensity μ k h X Y) (rowDensity μ k h W Y) ∂μ
  have hi := integral_mono (hX.const_mul (Real.exp (-2))) (hX.inf hW) point
  rw [integral_const_mul, (slab_bounds hβ).rowDensity_one (μ := μ) hh.weight X, mul_one] at hi
  exact hi

/-- In the common temporal chart all input dependence of a one-link
change is in the corresponding one-link kinetic factor. -/
theorem temporal_one_link_factor (β : ℝ) (X W Y : Leaf SUtwo a n) (e : Tile a n)
    (same : ∀ d, d ≠ e → X d = W d) :
    kin a β X Y * Real.exp (-β * SUtwo.price (W e * (Y e)⁻¹)) =
      kin a β W Y * Real.exp (-β * SUtwo.price (X e * (Y e)⁻¹)) := by
  have hd :
      transition a X Y 1 - transition a W Y 1 =
        SUtwo.price (X e * (Y e)⁻¹) - SUtwo.price (W e * (Y e)⁻¹) := by
    unfold transition
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · simp [connect]
    · intro d _ h
      simp [connect, same d h]
    · simp
  have he : -β * transition a X Y 1 + (-β * SUtwo.price (W e * (Y e)⁻¹)) =
      -β * transition a W Y 1 + (-β * SUtwo.price (X e * (Y e)⁻¹)) := by
    linarith only [congrArg (fun t : ℝ => β * t) hd]
  calc
    _ = Real.exp (-β * transition a X Y 1 + (-β * SUtwo.price (W e * (Y e)⁻¹))) :=
      (Real.exp_add _ _).symm
    _ = Real.exp (-β * transition a W Y 1 + (-β * SUtwo.price (X e * (Y e)⁻¹))) := congrArg _ he
    _ = _ := Real.exp_add _ _

private def centeredProduct (c u v : S3) : SUtwo.El :=
  Φ ⟨(c : ℍ[ℝ]) * (u : ℍ[ℝ]) * (v : ℍ[ℝ]), by
    change (c : ℍ[ℝ]) * (u : ℍ[ℝ]) * (v : ℍ[ℝ]) ∈ Metric.sphere (0 : ℍ[ℝ]) 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_mul, norm_mul, unit_of c, unit_of u, unit_of v, one_mul, one_mul]⟩

/-- The ordered siblings themselves meet in positive physical child mass. -/
theorem reordered_source_mass {β : ℝ} (hβ : 0 ≤ β) (X : Leaf SUtwo a n) (e : Tile a n)
    (c u v : S3)
    (hu : ‖(u : ℍ[ℝ]) - 1‖ ≤ 1 / Real.sqrt (2 * (1 + β)))
    (hv : ‖(v : ℍ[ℝ]) - 1‖ ≤ 1 / Real.sqrt (2 * (1 + β))) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let P := Function.update X e (centeredProduct c u v)
    let Q := Function.update X e (centeredProduct c v u)
    Real.exp (-2) ≤ ∫ Y, min (rowDensity μ k h P Y) (rowDensity μ k h Q Y) ∂μ := by
  apply physical_one_close_link_mass hβ _ _ e
  · intro d hd
    rw [Function.update_of_ne hd, Function.update_of_ne hd]
  · rw [Function.update_self, Function.update_self]
    unfold centeredProduct
    rw [lift_Φ, lift_Φ]
    change ‖(c : ℍ[ℝ]) * (u : ℍ[ℝ]) * (v : ℍ[ℝ]) -
      (c : ℍ[ℝ]) * (v : ℍ[ℝ]) * (u : ℍ[ℝ])‖ ≤ _
    rw [mul_assoc, mul_assoc, ← mul_sub, norm_mul, unit_of c, one_mul]
    exact ordered_siblings_at_crossing_scale hβ _ _ hu hv

end

end Foundations.Substitutions.WilsonTick
