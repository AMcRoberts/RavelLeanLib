import Foundations.Substitutions.WilsonTick.ClosePhysicalMatch
import Foundations.Substitutions.WilsonTick.Covariance
import Foundations.Spectral.MatchedTransport

/-! The residual of a one-link source edit in a common temporal frame. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Foundations.Substitutions.WilsonTick.Orient
open Foundations.Substitutions.WilsonTick.Bridge
open scoped Quaternion
open scoped BigOperators

noncomputable section

variable {n : Side} {a : Axis}

def temporalWeight (β : ℝ) (X Y : Leaf SUtwo a n) : ℝ :=
  kin a β X Y * (evenPart a β Y * top (trans n SUtwo a) (heatR a β) Y)

def temporalNormalizer (β : ℝ) (X : Leaf SUtwo a n) : ℝ :=
  ∫ Y, temporalWeight β X Y ∂trans n SUtwo a

def temporalRow (β : ℝ) (X Y : Leaf SUtwo a n) : ℝ :=
  temporalWeight β X Y / temporalNormalizer β X

private theorem op_temporal {β : ℝ} (hβ : 0 ≤ β) (X : Leaf SUtwo a n)
    {F : Leaf SUtwo a n → ℝ} (hF : BM F)
    (hinv : ∀ (s : Thread SUtwo a n) Y, F (repaint a Y s) = F Y) :
    op (trans n SUtwo a) (heatR a β) F X =
      evenPart a β X * ∫ Y, kin a β X Y * (evenPart a β Y * F Y) ∂trans n SUtwo a := by
  unfold op
  rw [heat_factor hβ X hF hinv]
  simp_rw [weight_one, mul_assoc, integral_const_mul]

/-- For physical observables the common temporal chart represents the
actual vacuum transfer. -/
theorem temporal_ratio_eq {β : ℝ} (hβ : 0 ≤ β) (X : Leaf SUtwo a n)
    {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (hinv : ∀ (s : Thread SUtwo a n) Y, f (repaint a Y s) = f Y) :
    ratio (trans n SUtwo a) (heatR a β) (top (trans n SUtwo a) (heatR a β)) f X =
      ∫ Y, temporalRow β X Y * f Y ∂trans n SUtwo a := by
  let μ := trans n SUtwo a
  let h := top μ (heatR a β)
  have hh : Ground μ (heatR a β) (lam μ (heatR a β)) h := heat_ground hβ
  have hG : ∀ (s : Thread SUtwo a n) Y, h (repaint a Y s) = h Y := fun s Y => top_repaint hβ Y s
  have hGf : ∀ (s : Thread SUtwo a n) Y,
      f (repaint a Y s) * h (repaint a Y s) = f Y * h Y := by
    intro s Y
    rw [hinv, hG]
  change ratio μ (heatR a β) h f X = _
  unfold ratio
  rw [op_temporal hβ X (hf.mul hh.bm) hGf, op_temporal hβ X hh.bm hG,
    mul_div_mul_left _ _ (by unfold evenPart; positivity)]
  unfold temporalRow temporalNormalizer
  simp_rw [div_mul_eq_mul_div, integral_div]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y => by unfold temporalWeight; ring

lemma temporalNormalizer_pos {β : ℝ} (hβ : 0 ≤ β) (X : Leaf SUtwo a n) :
    0 < temporalNormalizer β X := by
  let μ := trans n SUtwo a
  let h := top μ (heatR a β)
  have hh : Ground μ (heatR a β) (lam μ (heatR a β)) h := heat_ground hβ
  have hG : ∀ (s : Thread SUtwo a n) Y, h (repaint a Y s) = h Y := fun s Y => top_repaint hβ Y s
  have e : evenPart a β X * temporalNormalizer β X = lam μ (heatR a β) * h X := by
    rw [← hh.eigen, op_temporal hβ X hh.bm hG]
    rfl
  have hp : 0 < evenPart a β X := by unfold evenPart; positivity
  have hprod : 0 < evenPart a β X * temporalNormalizer β X :=
    e ▸ mul_pos hh.lam_pos (hh.weight.pos X)
  by_contra! h
  exact (not_le_of_gt hprod) (mul_nonpos_of_nonneg_of_nonpos hp.le h)

/-- After one physical step, the likelihood change in the temporal chart
from a single input edit is read on a single child coordinate. -/
theorem temporal_residual_likelihood {β : ℝ} (hβ : 0 ≤ β) (X W Y : Leaf SUtwo a n) (e : Tile a n)
    (same : ∀ d, d ≠ e → X d = W d) :
    temporalRow β X Y =
      ((temporalNormalizer β W / temporalNormalizer β X) *
        Real.exp (-β * (SUtwo.price (X e * (Y e)⁻¹) - SUtwo.price (W e * (Y e)⁻¹)))) *
        temporalRow β W Y := by
  have hn := (temporalNormalizer_pos hβ W).ne'
  have hX := (temporalNormalizer_pos hβ X).ne'
  have he := temporal_one_link_factor β X W Y e same
  have hk : kin a β X Y =
      Real.exp (-β * (SUtwo.price (X e * (Y e)⁻¹) - SUtwo.price (W e * (Y e)⁻¹))) * kin a β W Y := by
    have h := (eq_div_iff (Real.exp_pos (-β * SUtwo.price (W e * (Y e)⁻¹))).ne').mpr he
    calc
      _ = kin a β W Y * (Real.exp (-β * SUtwo.price (X e * (Y e)⁻¹)) /
          Real.exp (-β * SUtwo.price (W e * (Y e)⁻¹))) := by rw [← mul_div_assoc]; exact h
      _ = _ := by
        rw [← Real.exp_sub, show -β * SUtwo.price (X e * (Y e)⁻¹) -
            (-β * SUtwo.price (W e * (Y e)⁻¹)) =
          -β * (SUtwo.price (X e * (Y e)⁻¹) - SUtwo.price (W e * (Y e)⁻¹)) by ring]
        exact mul_comm _ _
  unfold temporalRow temporalWeight
  rw [hk]
  field_simp

/-- The same vacuum is a ground state for the temporal kernel used to
carry the local likelihood. -/
theorem temporal_kernel_ground {β : ℝ} (hβ : 0 ≤ β) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    Ground μ (fun X Y => Slice.weight a β X Y 1) (lam μ k) h := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  have hh : Ground μ k (lam μ k) h := heat_ground hβ
  refine ⟨hh.bm, hh.low, hh.lam_pos, ?_⟩
  intro X
  calc
    _ = op μ k h X := (heat_factor hβ X hh.bm (fun s Y => top_repaint hβ Y s)).symm
    _ = _ := hh.eigen X

lemma temporal_row_ground_density (β : ℝ) (X Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    temporalRow β X Y = rowDensity μ (fun V W => Slice.weight a β V W 1) h X Y := by
  let h := top (trans n SUtwo a) (heatR a β)
  have e (W : Leaf SUtwo a n) :
      Slice.weight a β X W 1 * h W = evenPart a β X * temporalWeight β X W := by
    rw [weight_one]
    unfold temporalWeight
    ring
  change temporalRow β X Y = rowDensity (trans n SUtwo a) (fun V W => Slice.weight a β V W 1) h X Y
  unfold rowDensity op
  simp_rw [e]
  rw [integral_const_mul, mul_div_mul_left _ _ (by unfold evenPart; positivity)]
  rfl

/-- Re-reading the local likelihood at the next slice uses the same
actual two-slab conditional law with both temporal threads fixed to one. -/
theorem temporal_residual_bridge {β : ℝ} (hβ : 0 ≤ β) (X Y Z : Leaf SUtwo a n) :
    (temporalRow β X Y * temporalRow β Y Z) /
        (∫ W, temporalRow β X W * temporalRow β W Z ∂trans n SUtwo a) =
      threadedMiddle β X Z 1 1 Y := by
  simp_rw [temporal_row_ground_density]
  exact (temporal_kernel_ground (a := a) (n := n) hβ).rowDensity_bridge X Y Z

theorem temporal_kernel_bounds {β : ℝ} (hβ : 0 ≤ β) :
    Bounds (fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1)
      (Real.exp (-β * slabRange a n)) where
  meas := ((weight_cont a β).comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).stronglyMeasurable
  pos := Real.exp_pos _
  low := fun X Y => weight_low hβ X Y 1
  high := fun X Y => weight_le_one hβ X Y 1

theorem temporal_row_normalized {β : ℝ} (hβ : 0 ≤ β) (X : Leaf SUtwo a n) :
    (∫ Y, temporalRow β X Y ∂trans n SUtwo a) = 1 := by
  simp_rw [temporal_row_ground_density]
  exact (temporal_kernel_bounds hβ).rowDensity_one (temporal_kernel_ground hβ).weight X

/-- The local likelihood is an exponential of a linear quaternion readout. -/
theorem temporal_residual_inner_likelihood {β : ℝ} (hβ : 0 ≤ β) (X W Y : Leaf SUtwo a n)
    (e : Tile a n) (same : ∀ d, d ≠ e → X d = W d) :
    temporalRow β X Y =
      ((temporalNormalizer β W / temporalNormalizer β X) *
        Real.exp (β * inner ℝ (lift (Y e) : ℍ[ℝ])
          ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])))) * temporalRow β W Y := by
  have price (V : Leaf SUtwo a n) :
      SUtwo.price (V e * (Y e)⁻¹) =
        1 - inner ℝ (lift (Y e) : ℍ[ℝ]) (lift (V e) : ℍ[ℝ]) := by
    have h := price_Φ (lift (V e * (Y e)⁻¹))
    rw [Φ_lift, lift_mul, lift_inv] at h
    rw [h, real_inner_comm (lift (V e) : ℍ[ℝ]) (lift (Y e) : ℍ[ℝ]), Quaternion.inner_def]
  rw [temporal_residual_likelihood hβ X W Y e same, price X, price W, inner_sub_right]
  congr 3
  ring

def temporalLinkResidual (β : ℝ) (X W : Leaf SUtwo a n) (e : Tile a n)
    (Y : Leaf SUtwo a n) : ℝ :=
  (temporalNormalizer β W / temporalNormalizer β X) *
      Real.exp (β * inner ℝ (lift (Y e) : ℍ[ℝ])
        ((lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ]))) - 1

/-- The second cut re-reads the one-link mismatch by averaging it against
the actual baseline two-slab bridge. The new residual can depend on the
whole new leaf through that bridge, so this step is not a locality assumption. -/
theorem temporal_residual_next_cut {β : ℝ} (hβ : 0 ≤ β) (X W Z : Leaf SUtwo a n)
    (e : Tile a n) (same : ∀ d, d ≠ e → X d = W d) :
    (∫ Y, temporalRow β X Y * temporalRow β Y Z ∂trans n SUtwo a) /
      (∫ Y, temporalRow β W Y * temporalRow β Y Z ∂trans n SUtwo a) - 1 =
      ∫ Y, temporalLinkResidual β X W e Y * threadedMiddle β W Z 1 1 Y ∂trans n SUtwo a := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have hg := temporal_kernel_ground (a := a) (n := n) hβ
  let c := (h Z / (l ^ 2 * h W)) * (evenPart a β W * evenPart a β Z *
    Real.exp (-β * (2 * Fintype.card (Tile a n))))
  have hp : 0 < c := by
    unfold c evenPart
    exact mul_pos (div_pos (hg.weight.pos _) (mul_pos (pow_pos hg.lam_pos _) (hg.weight.pos _)))
      (by positivity)
  have hpair (Y : Leaf SUtwo a n) :
      temporalRow β W Y * temporalRow β Y Z =
        c * Real.exp (middleScore β (endSignal W Z 1 1) Y) := by
    rw [temporal_row_ground_density, temporal_row_ground_density, hg.rowDensity_two_step,
      threaded_middle_factor]
    unfold c
    ring
  have hc : Continuous fun Y => temporalRow β W Y * temporalRow β Y Z := by
    simp_rw [hpair]
    exact continuous_const.mul (Real.continuous_exp.comp (middle_score_cont β _))
  have hr : Continuous (temporalLinkResidual β X W e) := by
    unfold temporalLinkResidual
    have hq : Continuous (fun Y : Leaf SUtwo a n => (lift (Y e) : ℍ[ℝ])) :=
      (continuous_subtype_val.comp lift_cont).comp (continuous_apply e)
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (hq.inner continuous_const)))).sub continuous_const
  have hm : 0 < ∫ Y, temporalRow β W Y * temporalRow β Y Z ∂μ := by
    simp_rw [hpair]
    rw [integral_const_mul]
    exact mul_pos hp (middle_partition_pos β _)
  have e₀ (Y : Leaf SUtwo a n) :
      temporalRow β X Y = (1 + temporalLinkResidual β X W e Y) * temporalRow β W Y := by
    rw [temporal_residual_inner_likelihood hβ X W Y e same]
    unfold temporalLinkResidual
    ring
  simp_rw [e₀]
  rw [Foundations.Spectral.MatchedTransport.relative_residual_at_cut
    (temporalRow β W) (fun Y => temporalRow β Y Z) (temporalLinkResidual β X W e)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hr.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hm.ne']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y =>
    congrArg (fun r : ℝ => temporalLinkResidual β X W e Y * r)
      (temporal_residual_bridge hβ W Y Z)

/-- The physical gauge average is the integral of the temporal-frame
rows. Thus removing the frame is a further conditional average of a
relative residual, not a new family of independent responses. -/
theorem physical_row_gauge_average {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    rowDensity μ k h X Y = ∫ s, temporalRow β X (repaint a Y s) ∂threads n SUtwo a := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have ht : Ground μ (fun V W => Slice.weight a β V W 1) l h := temporal_kernel_ground hβ
  have hh : Ground μ k l h := heat_ground hβ
  have e (s : Thread SUtwo a n) :
      temporalRow β X (repaint a Y s) = Slice.weight a β X Y s * h Y / (l * h X) := by
    rw [temporal_row_ground_density]
    change Slice.weight a β X (repaint a Y s) 1 * h (repaint a Y s) /
      op μ (fun V W => Slice.weight a β V W 1) h X =
      Slice.weight a β X Y s * h Y / (l * h X)
    rw [ht.eigen X]
    have hrepaint : h (repaint a Y s) = h Y := top_repaint hβ Y s
    simp only [← weight_second, hrepaint]
  change rowDensity μ k h X Y = _
  simp_rw [e]
  rw [integral_div, integral_mul_const]
  unfold rowDensity
  rw [hh.eigen X]
  rfl

/-- The unnormalized contribution of a temporal frame has an explicit
positive weight. This provides the integration hypotheses for the gauge
projection of any bounded score. -/
theorem temporal_frame_weight {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf SUtwo a n)
    (s : Thread SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let l := lam μ k
    temporalRow β X (repaint a Y s) =
      Slice.weight a β X Y s * h Y / (l * h X) := by
  rw [temporal_row_ground_density]
  change Slice.weight a β X (repaint a Y s) 1 *
    top (trans n SUtwo a) (heatR a β) (repaint a Y s) /
    op (trans n SUtwo a) (fun V W => Slice.weight a β V W 1)
      (top (trans n SUtwo a) (heatR a β)) X = _
  rw [(temporal_kernel_ground hβ).eigen X]
  simp only [← weight_second, top_repaint hβ]

/-- Changing the endpoint amounts to an exponential tilt on the actual
middle slice. The output weight cancels at normalization. The input
weight can be the law pushed forward from any earlier cut. -/
theorem temporal_endpoint_tilt {β : ℝ} (hβ : 0 ≤ β) (input : Leaf SUtwo a n → ℝ)
    (Y Z Z' : Leaf SUtwo a n) :
    (input Y * temporalRow β Y Z') /
      (∫ W, input W * temporalRow β W Z' ∂trans n SUtwo a) =
    (input Y * temporalRow β Y Z *
      Real.exp (-β * (transition a Y Z' 1 - transition a Y Z 1))) /
      (∫ W, input W * temporalRow β W Z *
        Real.exp (-β * (transition a W Z' 1 - transition a W Z 1)) ∂trans n SUtwo a) := by
  let c := (evenPart a β Z' * top (trans n SUtwo a) (heatR a β) Z') /
    (evenPart a β Z * top (trans n SUtwo a) (heatR a β) Z)
  -- Only the output factor needs positivity. The kinetic ratio is
  -- exact, including for simultaneous edits of several links.
  have hh := (heat_ground (G := SUtwo) (a := a) (n := n) hβ).weight
  have output_pos (W : Leaf SUtwo a n) :
      0 < evenPart a β W * top (trans n SUtwo a) (heatR a β) W := by
    exact mul_pos (Real.exp_pos _) (hh.pos _)
  have hc : 0 < c := div_pos (output_pos Z') (output_pos Z)
  have law (W : Leaf SUtwo a n) :
      input W * temporalRow β W Z' = c * (input W * temporalRow β W Z *
        Real.exp (-β * (transition a W Z' 1 - transition a W Z 1))) := by
    have hk : kin a β W Z' =
        kin a β W Z * Real.exp (-β * (transition a W Z' 1 - transition a W Z 1)) := by
      unfold kin
      rw [← Real.exp_add]
      congr 1
      ring
    unfold temporalRow temporalWeight
    rw [hk]
    dsimp only [c]
    have hm : evenPart a β Z ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hm, (hh.pos Z).ne', (temporalNormalizer_pos hβ W).ne']
  simp_rw [law, integral_const_mul]
  exact mul_div_mul_left _ _ hc.ne'

/-- At each cut the full middle law has an ancestor decomposition. The
input weight is the density before the middle slice, with no locality
restriction on that density. -/
theorem temporal_ancestor_factor {β : ℝ} (hβ : 0 ≤ β)
    (input : Leaf SUtwo a n → ℝ) (X Y Z : Leaf SUtwo a n) :
    input X * temporalRow β X Y * temporalRow β Y Z =
      (input X * (∫ W, temporalRow β X W * temporalRow β W Z ∂trans n SUtwo a)) *
        threadedMiddle β X Z 1 1 Y := by
  let μ := trans n SUtwo a
  let k := heatR (G := SUtwo) (n := n) a β
  let h := top μ k
  let l := lam μ k
  have hg := temporal_kernel_ground (a := a) (n := n) hβ
  let c := (h Z / (l ^ 2 * h X)) * (evenPart a β X * evenPart a β Z *
    Real.exp (-β * (2 * Fintype.card (Tile a n))))
  have hp : 0 < c := by
    unfold c evenPart
    exact mul_pos (div_pos (hg.weight.pos _) (mul_pos (pow_pos hg.lam_pos _) (hg.weight.pos _)))
      (by positivity)
  have hI : 0 < ∫ W, temporalRow β X W * temporalRow β W Z ∂μ := by
    have hpair (W : Leaf SUtwo a n) :
        temporalRow β X W * temporalRow β W Z =
          c * Real.exp (middleScore β (endSignal X Z 1 1) W) := by
      rw [temporal_row_ground_density, temporal_row_ground_density, hg.rowDensity_two_step,
        threaded_middle_factor]
      unfold c
      ring
    simp_rw [hpair]
    rw [integral_const_mul]
    exact mul_pos hp (middle_partition_pos β _)
  rw [← temporal_residual_bridge hβ X Y Z]
  have hne : (∫ W, temporalRow β X W * temporalRow β W Z ∂trans n SUtwo a) ≠ 0 :=
    hI.ne'
  field_simp [hne]

/-- The exact score of moving the output endpoint, including edits that
touch multiple links. Its conjugate norm is bounded by the total chordal
length of the edit in the common temporal frame. -/
theorem endpoint_score_bound {β : ℝ} (hβ : 0 ≤ β) (Y Z Z' : Leaf SUtwo a n) :
    |-β * (transition a Y Z' 1 - transition a Y Z 1)| ≤
      β * ∑ e, ‖(lift (Z' e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖ := by
  have price (x y : SUtwo.El) :
      SUtwo.price (x * y⁻¹) = 1 - inner ℝ (lift y : ℍ[ℝ]) (lift x : ℍ[ℝ]) := by
    have he := price_Φ (lift (x * y⁻¹))
    rw [Φ_lift, lift_mul, lift_inv] at he
    rw [he, real_inner_comm (lift x : ℍ[ℝ]) (lift y : ℍ[ℝ]), Quaternion.inner_def]
  have score : -β * (transition a Y Z' 1 - transition a Y Z 1) =
      β * ∑ e, inner ℝ ((lift (Z' e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ]))
        (lift (Y e) : ℍ[ℝ]) := by
    unfold transition
    simp only [connect, Pi.one_apply, mul_one, inv_one, price, ← Finset.sum_sub_distrib,
      inner_sub_left]
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [score, abs_mul, abs_of_nonneg hβ]
  apply mul_le_mul_of_nonneg_left _ hβ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  simpa only [lift_norm, mul_one] using abs_real_inner_le_norm
    ((lift (Z' e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])) (lift (Y e) : ℍ[ℝ])

/-- A separated pair of edits in the actual middle leaf factors at fixed
endpoints and fixed exterior. Both its spatial and temporal terms split. -/
theorem threaded_middle_separated (β : ℝ) (X Z : Leaf SUtwo a n)
    (u v : Thread SUtwo a n) {B C : Finset (Tile a n)}
    {Y YB YC : Leaf SUtwo a n}
    (hB : ∀ p, p ∉ B → YB p = Y p) (hC : ∀ p, p ∉ C → YC p = Y p)
    (hCB : ∀ p, p ∈ B → YC p = Y p)
    (separated : ∀ f, ¬ (touches a B f ∧ touches a C f)) :
    threadedMiddle β X Z u v (joinAt B YB YC) * threadedMiddle β X Z u v Y =
      threadedMiddle β X Z u v YB * threadedMiddle β X Z u v YC := by
  classical
  let s := endSignal X Z u v
  have hpot := potential_mixed (a := a) hB hC
  have hempty : Finset.univ.filter (fun f => touches a B f ∧ touches a C f) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun f _ => separated f
  rw [hempty, Finset.sum_empty] at hpot
  have hkin :
      (∑ e, inner ℝ (lift (joinAt B YB YC e) : ℍ[ℝ]) (s e)) +
      (∑ e, inner ℝ (lift (Y e) : ℍ[ℝ]) (s e)) =
      (∑ e, inner ℝ (lift (YB e) : ℍ[ℝ]) (s e)) +
      (∑ e, inner ℝ (lift (YC e) : ℍ[ℝ]) (s e)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e ∈ B
    · simp [joinAt, he, hCB e he]
    · simp [joinAt, he, hB e he, add_comm]
  have hscore : middleScore β s (joinAt B YB YC) + middleScore β s Y =
      middleScore β s YB + middleScore β s YC := by
    unfold middleScore
    linear_combination -β * hpot + β * hkin
  simp only [threaded_middle_normalized, Spectral.MatchedExchange.normalized,
    div_mul_div_comm, ← Real.exp_add]
  exact congrArg (fun t : ℝ => Real.exp t /
    ((∫ y, Real.exp (middleScore β s y) ∂trans n SUtwo a) *
      ∫ y, Real.exp (middleScore β s y) ∂trans n SUtwo a)) hscore

end

end Foundations.Substitutions.WilsonTick
