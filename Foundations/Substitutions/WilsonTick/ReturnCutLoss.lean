import Foundations.Substitutions.WilsonTick.LongStrip
import Foundations.Substitutions.WilsonTick.PairLift

/-! A temporal return closes one cut of the paired Wilson history.
The common direct and crossed weights cancel before the signed readout
is propagated. Several cuts multiply their retained fractions. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Orient
open scoped Quaternion BigOperators

noncomputable section

variable {a : Axis} {n : Side}

/-- The mass retained after deleting the common weight at a cut with
signed crossing action (c). -/
def cutRetained (c : ℝ) : ℝ := 1 - Real.exp (-(max 0 c))

theorem cutRetained_nonneg (c : ℝ) : 0 ≤ cutRetained c := by
  unfold cutRetained
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))

private theorem min_one_cross (c : ℝ) :
    min 1 (Real.exp (-c)) = Real.exp (-(max 0 c)) := by
  rcases le_total c 0 with hc | hc
  · rw [max_eq_left hc, neg_zero, Real.exp_zero, min_eq_left]
    exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr hc)
  · rw [max_eq_right hc, min_eq_right]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)

/-- This is the unmatched kernel used by the actual temporal transfer,
with its fractional loss expressed by the signed Wilson seam action. -/
theorem temporal_unmatched_cut {β : ℝ} (hβ : 0 ≤ β) (X W Y Z : Leaf SUtwo a n) :
    unmatchedPair (trans n SUtwo a) (fun V T => Slice.weight a β V T 1)
        (top (trans n SUtwo a) (heatR a β)) (X, W) (Y, Z) =
      temporalRow β X Y * temporalRow β W Z *
        cutRetained (β * stripContact X W Y Z) := by
  let d := temporalRow β X Y * temporalRow β W Z
  have hd : 0 ≤ d := by
    unfold d
    simp_rw [temporal_row_ground_density]
    exact mul_nonneg
      ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
      ((temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _)
  unfold unmatchedPair
  simp only
  simp_rw [← temporal_row_ground_density]
  rw [temporal_cross_cost β X W Y Z]
  change d - min d (Real.exp (-β * stripContact X W Y Z) * d) = _
  rw [neg_mul, mul_comm (Real.exp _) d]
  have hm : min d (d * Real.exp (-(β * stripContact X W Y Z))) =
      d * min 1 (Real.exp (-(β * stripContact X W Y Z))) := by
    rw [mul_min_of_nonneg _ _ hd, mul_one]
  rw [hm, min_one_cross]
  unfold cutRetained d
  ring

/-- The full product identity along a realized pair of Wilson
histories. A single action-free cut kills the signed transport. -/
theorem temporal_unmatched_history {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (X W : History a n) :
    (∏ j ∈ Finset.range N,
      unmatchedPair (trans n SUtwo a) (fun V T => Slice.weight a β V T 1)
        (top (trans n SUtwo a) (heatR a β)) (X j, W j) (X (j+1), W (j+1))) =
      pairedHistory β N X W * ∏ j ∈ Finset.range N,
        cutRetained (β * stripContact (X j) (W j) (X (j+1)) (W (j+1))) := by
  simp_rw [temporal_unmatched_cut hβ]
  rw [Finset.prod_mul_distrib]
  rfl

/-- Matching budgets accumulate along the path. The estimate uses the
sum of common fractions, including at cuts where the action is zero. -/
theorem cut_retention_product_bound {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    (∏ i ∈ s, cutRetained (c i)) ≤
      Real.exp (-(∑ i ∈ s, Real.exp (-(max 0 (c i))))) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  apply Finset.prod_le_prod
  · exact fun i _ => cutRetained_nonneg (c i)
  · intro i _
    unfold cutRetained
    linarith only [Real.add_one_le_exp (-Real.exp (-(max 0 (c i))))]

/-- Each cut with action at most (B) contributes at least
(e^{-B}) to the matching budget. -/
theorem cut_retention_good_cuts {ι : Type*} [DecidableEq ι] (s g : Finset ι) (hg : g ⊆ s)
    (c : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (good : ∀ i ∈ g, c i ≤ B) :
    (∏ i ∈ s, cutRetained (c i)) ≤
      Real.exp (-((g.card : ℝ) * Real.exp (-B))) := by
  refine (cut_retention_product_bound s c).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  calc
    _ = ∑ _ ∈ g, Real.exp (-B) := by simp
    _ ≤ ∑ i ∈ g, Real.exp (-(max 0 (c i))) :=
      Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr (neg_le_neg (max_le hB (good i hi)))
    _ ≤ ∑ i ∈ s, Real.exp (-(max 0 (c i))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hg fun i _ _ => (Real.exp_pos _).le

/-- An exact match in the collar can be distributed across both
sides of the cut. On each link one side must have zero discrepancy. -/
theorem strip_contact_zero_of_disjoint {X W Y Z : Leaf SUtwo a n}
    (same : ∀ e, X e = W e ∨ Y e = Z e) : stripContact X W Y Z = 0 := by
  unfold stripContact
  apply Finset.sum_eq_zero
  intro e _
  rcases same e with h | h <;> simp [h]

/-- Shared bulk disappears from the crossing action. The cost counts
only links in the collar where both incoming and outgoing histories
can differ. The two sides of the cut can use different bounds. -/
theorem strip_contact_collar_bound {X W Y Z : Leaf SUtwo a n}
    (C : Finset (Tile a n)) {r s : ℝ} (hr : 0 ≤ r)
    (same : ∀ e ∉ C, X e = W e ∨ Y e = Z e)
    (left : ∀ e ∈ C, ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ ≤ r)
    (right : ∀ e ∈ C, ‖(lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖ ≤ s) :
    |stripContact X W Y Z| ≤ (C.card : ℝ) * (r * s) := by
  classical
  let d := fun e : Tile a n => ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖ *
    ‖(lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖
  refine (strip_contact_bound X W Y Z).trans ?_
  change (∑ e, d e) ≤ _
  have hs : (∑ e ∈ C, d e) = ∑ e, d e := by
    apply Finset.sum_subset (Finset.subset_univ C)
    intro e _ he
    rcases same e he with h | h <;> simp [d, h]
  rw [← hs]
  calc
    _ ≤ ∑ _ ∈ C, r * s := Finset.sum_le_sum fun e he =>
      mul_le_mul (left e he) (right e he) (norm_nonneg _) hr
    _ = _ := by simp

/-- A realized matching collar removes the entire unmatched history,
independent of the holonomies in the parts that were glued. -/
theorem temporal_unmatched_history_zero_of_matching_cut {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (X W : History a n) {j : ℕ} (hj : j < N)
    (same : ∀ e, X j e = W j e ∨ X (j+1) e = W (j+1) e) :
    (∏ i ∈ Finset.range N,
      unmatchedPair (trans n SUtwo a) (fun V T => Slice.weight a β V T 1)
        (top (trans n SUtwo a) (heatR a β)) (X i, W i) (X (i+1), W (i+1))) = 0 := by
  rw [temporal_unmatched_history hβ]
  have zero : cutRetained (β * stripContact (X j) (W j) (X (j+1)) (W (j+1))) = 0 := by
    simp [cutRetained, strip_contact_zero_of_disjoint same]
  rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj) zero, mul_zero]

/-- The matched fractions give a pathwise Wilson loss bound at any
collection of realized collars with controlled crossing action. -/
theorem temporal_unmatched_history_of_good_cuts {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) (X W : History a n) (g : Finset ℕ) (hg : g ⊆ Finset.range N)
    {B : ℝ} (hB : 0 ≤ B)
    (good : ∀ j ∈ g, β * stripContact (X j) (W j) (X (j+1)) (W (j+1)) ≤ B) :
    (∏ j ∈ Finset.range N,
      unmatchedPair (trans n SUtwo a) (fun V T => Slice.weight a β V T 1)
        (top (trans n SUtwo a) (heatR a β)) (X j, W j) (X (j+1), W (j+1))) ≤
      pairedHistory β N X W * Real.exp (-((g.card : ℝ) * Real.exp (-B))) := by
  rw [temporal_unmatched_history hβ]
  have hn (V T : Leaf SUtwo a n) : 0 ≤ temporalRow β V T := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _
  have hp : 0 ≤ pairedHistory β N X W :=
    Finset.prod_nonneg fun j _ => mul_nonneg (hn _ _) (hn _ _)
  exact mul_le_mul_of_nonneg_left (cut_retention_good_cuts _ g hg _ hB good) hp

/-- A set of likely matching collars in the direct child law gives
loss in the actual positive transfer. The probability is taken in the
unglued physical temporal rows. -/
theorem temporal_cut_loss_on_event {β : ℝ} (hβ : 0 ≤ β) (X W : Leaf SUtwo a n)
    (E : Set (Leaf SUtwo a n × Leaf SUtwo a n)) (hE : MeasurableSet E)
    {B : ℝ} (hB : 0 ≤ B)
    (good : ∀ q ∈ E, β * stripContact X W q.1 q.2 ≤ B) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let D := fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
      temporalRow β X q.1 * temporalRow β W q.2
    pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
      1 - Real.exp (-B) * ∫ q in E, D q ∂(μ.prod μ) := by
  intro μ h D
  let k := fun V T : Leaf SUtwo a n => Slice.weight a β V T 1
  let M := fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
    min (D q) (temporalRow β X q.2 * temporalRow β W q.1)
  have Hb := temporal_kernel_bounds (a := a) (n := n) hβ
  have Hh := temporal_kernel_ground (a := a) (n := n) hβ
  have bm (V : Leaf SUtwo a n) : BM (temporalRow β V) := by
    have eq : temporalRow β V = rowDensity μ k h V := by
      funext Y
      exact temporal_row_ground_density β V Y
    rw [eq]
    exact Hb.rowDensity_bm Hh.bm V
  have d : BM D := (Replica.bm_comp (bm X) measurable_fst).mul
    (Replica.bm_comp (bm W) measurable_snd)
  have c : BM (fun q : Leaf SUtwo a n × Leaf SUtwo a n =>
      temporalRow β X q.2 * temporalRow β W q.1) :=
    (Replica.bm_comp (bm X) measurable_snd).mul (Replica.bm_comp (bm W) measurable_fst)
  have mInt : Integrable M (μ.prod μ) := d.int.inf c.int
  apply Hb.pair_survival_from_overlap Hh.weight
  have point : ∀ q, E.indicator (fun p => Real.exp (-B) * D p) q ≤ M q := by
    intro q
    have row (V T : Leaf SUtwo a n) : 0 ≤ temporalRow β V T := by
      rw [temporal_row_ground_density]
      exact Hb.rowDensity_nonneg Hh.weight V T
    have dn : 0 ≤ D q := mul_nonneg (row _ _) (row _ _)
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq]
      have g := good q hq
      have hc : Real.exp (-B) ≤ Real.exp (-β * stripContact X W q.1 q.2) :=
        Real.exp_le_exp.mpr (by linarith)
      change Real.exp (-B) * D q ≤
        min (D q) (temporalRow β X q.2 * temporalRow β W q.1)
      rw [temporal_cross_cost β X W q.1 q.2]
      have hd : Real.exp (-B) * D q ≤ 1 * D q :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB)) dn
      rw [one_mul] at hd
      exact le_min hd (mul_le_mul_of_nonneg_right hc dn)
    · rw [Set.indicator_of_notMem hq]
      exact le_min dn (mul_nonneg (row _ _) (row _ _))
  have integral := integral_mono ((d.int.const_mul (Real.exp (-B))).indicator hE) mInt point
  rw [integral_indicator hE, integral_const_mul] at integral
  simpa only [M, D, temporal_row_ground_density] using integral

/-- The cut kernel computes the signed physical Wilson readout after
any number of slabs, including winding traces invariant under repainting. -/
theorem physical_readout_via_return_cuts {β : ℝ} (hβ : 0 ≤ β)
    {f : Leaf SUtwo a n → ℝ} (hf : BM f)
    (inv : ∀ (s : Thread SUtwo a n) X, f (repaint a X s) = f X) (N : ℕ) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let T := pairStep μ (fun V W => Slice.weight a β V W 1) h
    (T^[N]) (replicaDifference f) = replicaDifference ((ratio μ (heatR a β) h)^[N] f) := by
  intro μ h T
  let k := fun V W : Leaf SUtwo a n => Slice.weight a β V W 1
  have e : ratio μ k h = fun g X => ∫ Y, temporalRow β X Y * g Y ∂μ := by
    funext g X
    simp_rw [temporal_row_ground_density]
    exact (integral_rowDensity_mul _ _ _).symm
  change (pairStep μ k h)^[N] (replicaDifference f) = _
  rw [(temporal_kernel_bounds hβ).pair_iter_intertwining (temporal_kernel_ground hβ).weight hf, e,
    physical_iter_in_temporal_frame hβ hf inv N]

end

end Foundations.Substitutions.WilsonTick
