import Foundations.Substitutions.WilsonTick.ReturnCutLoss
import Mathlib.Algebra.Order.Chebyshev

/-! The finite local matching step for the Wilson return cut.
Each type can have a different matched region in the two child rows.
The estimate charges only the number of local types and their common mass. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Orient
open scoped Quaternion BigOperators

noncomputable section

/-- The direct mass of matching types controls the square of their
common mass. The two lists of masses can have unmatched remainders. -/
theorem finite_type_match_mass {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i, min (p i) (q i)) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, p i * q i := by
  have hsum := sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := fun i => min (p i) (q i))
  rw [Finset.card_univ] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  rw [pow_two]
  exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hp i) (hq i)) (hp i)

/-- The finite-type matching estimate in the actual Wilson child law.
The two lists of regions need only be disjoint on their own sides.
Registered pairs of regions must carry bounded Wilson crossing action. -/
theorem temporal_cut_loss_from_local_types {a : Axis} {n : Side} {β : ℝ} (hβ : 0 ≤ β)
    (X W : Leaf SUtwo a n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (L R : ι → Set (Leaf SUtwo a n)) (hL : ∀ i, MeasurableSet (L i))
    (hR : ∀ i, MeasurableSet (R i)) (disjointL : Pairwise (fun i j => Disjoint (L i) (L j)))
    {B : ℝ} (hB : 0 ≤ B)
    (good : ∀ i y z, y ∈ L i → z ∈ R i → β * stripContact X W y z ≤ B) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let p := fun i => ∫ y in L i, temporalRow β X y ∂μ
    let q := fun i => ∫ z in R i, temporalRow β W z ∂μ
    let common := ∑ i, min (p i) (q i)
    pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
      1 - Real.exp (-B) * (common ^ 2 / (Fintype.card ι : ℝ)) := by
  classical
  intro μ h p q common
  let A := fun i => L i ×ˢ R i
  have hA : ∀ i, MeasurableSet (A i) := fun i => (hL i).prod (hR i)
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact Set.disjoint_left.mp (disjointL hij) hx.1 hy.1
  have bm (V : Leaf SUtwo a n) : BM (temporalRow β V) := by
    have eq : temporalRow β V = rowDensity μ (fun S T => Slice.weight a β S T 1) h V := by
      funext Y
      exact temporal_row_ground_density β V Y
    rw [eq]
    exact (temporal_kernel_bounds hβ).rowDensity_bm (temporal_kernel_ground hβ).bm V
  have row (V T : Leaf SUtwo a n) : 0 ≤ temporalRow β V T := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _
  let D := fun z : Leaf SUtwo a n × Leaf SUtwo a n =>
    temporalRow β X z.1 * temporalRow β W z.2
  have intD : Integrable D (μ.prod μ) := (bm X).int.mul_prod (bm W).int
  have cut := temporal_cut_loss_on_event hβ X W (⋃ i, A i)
    (MeasurableSet.iUnion hA) hB (fun z hz => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
      exact good i z.1 z.2 hi.1 hi.2)
  have e :
      (∫ z in ⋃ i, A i, D z ∂(μ.prod μ)) = ∑ i, p i * q i := by
    rw [integral_iUnion_fintype hA hdis (fun _ => intD.integrableOn)]
    exact Finset.sum_congr rfl fun i _ =>
      setIntegral_prod_mul (temporalRow β X) (temporalRow β W) (L i) (R i)
  have hcut :
      pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
        1 - Real.exp (-B) * ∫ z in ⋃ i, A i, D z ∂(μ.prod μ) := cut
  rw [e] at hcut
  have hp : ∀ i, 0 ≤ p i := fun i => integral_nonneg (row X)
  have hq : ∀ i, 0 ≤ q i := fun i => integral_nonneg (row W)
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlo : common ^ 2 / (Fintype.card ι : ℝ) ≤ ∑ i, p i * q i := by
    rw [div_le_iff₀ hcard, mul_comm]
    exact finite_type_match_mass p q hp hq
  exact hcut.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo (Real.exp_pos _).le) 1)

/-- The score of a child is the parental action difference in the
temporal frame. Differences of scores are exactly the cut action. -/
def returnScore {a : Axis} {n : Side} (β : ℝ) (X W Y : Leaf SUtwo a n) : ℝ :=
  β * (transition a W Y 1 - transition a X Y 1)

theorem return_score_cut {a : Axis} {n : Side} (β : ℝ) (X W Y Z : Leaf SUtwo a n) :
    β * stripContact X W Y Z = returnScore β X W Y - returnScore β X W Z := by
  unfold returnScore
  rw [← transition_cross_cost]
  ring

theorem return_score_continuous {a : Axis} {n : Side} (β : ℝ) (X W : Leaf SUtwo a n) :
    Continuous (returnScore β X W) := by
  have ht (V : Leaf SUtwo a n) : Continuous fun Y : Leaf SUtwo a n => transition a V Y 1 := by
    unfold transition
    refine continuous_finsetSum _ fun e _ => SUtwo.continuous_price.comp ?_
    unfold connect
    fun_prop
  exact ((ht W).sub (ht X)).const_mul β

/-- The same scalar which prices a cut is the exact log-likelihood
ratio of the two normalized child laws, up to a parent constant. -/
theorem temporal_row_return_score {a : Axis} {n : Side} {β : ℝ} (hβ : 0 ≤ β)
    (X W Y : Leaf SUtwo a n) :
    temporalRow β X Y =
      Real.exp (returnScore β X W Y -
        Real.log (temporalNormalizer β X / temporalNormalizer β W)) * temporalRow β W Y := by
  unfold temporalRow temporalWeight kin
  rw [Real.exp_sub, Real.exp_log (div_pos (temporalNormalizer_pos hβ X)
    (temporalNormalizer_pos hβ W))]
  have he : Real.exp (-β * transition a X Y 1) =
      Real.exp (returnScore β X W Y) * Real.exp (-β * transition a W Y 1) := by
    rw [← Real.exp_add]
    congr 1
    unfold returnScore
    ring
  rw [he]
  field_simp [(temporalNormalizer_pos hβ X).ne', (temporalNormalizer_pos hβ W).ne']

/-- An explicit finite family of return types. A shared score band of
width (b) gives a legal matched collar of action at most (b). -/
theorem temporal_cut_loss_from_score_bands {a : Axis} {n : Side} {β : ℝ} (hβ : 0 ≤ β)
    (X W : Leaf SUtwo a n) (m : ℕ) [NeZero m] (start : ℝ) {b : ℝ} (hb : 0 < b) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let E := fun i : Fin m =>
      (returnScore β X W) ⁻¹' Set.Ico (start + (i.val : ℝ) * b) (start + ((i.val : ℝ) + 1) * b)
    let common := ∑ i, min (∫ y in E i, temporalRow β X y ∂μ)
      (∫ y in E i, temporalRow β W y ∂μ)
    pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
      1 - Real.exp (-b) * (common ^ 2 / (m : ℝ)) := by
  intro μ h E common
  have hE (i : Fin m) : MeasurableSet (E i) :=
    (return_score_continuous β X W).measurable measurableSet_Ico
  have disj : Pairwise (fun i j : Fin m => Disjoint (E i) (E j)) := by
    have disj₀ (i j : Fin m) (hij : i < j) : Disjoint (E i) (E j) := by
      refine Set.disjoint_left.mpr fun y hy hz => ?_
      have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hle := mul_le_mul_of_nonneg_right hij' hb.le
      change _ ∧ returnScore β X W y < start + ((i.val : ℝ) + 1) * b at hy
      change start + (j.val : ℝ) * b ≤ returnScore β X W y ∧ _ at hz
      linarith only [hy.2, hz.1, hle]
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact disj₀ _ _ h
    · exact (disj₀ _ _ h).symm
  have good (i : Fin m) (y z : Leaf SUtwo a n) (hy : y ∈ E i) (hz : z ∈ E i) :
      β * stripContact X W y z ≤ b := by
    rw [return_score_cut]
    change _ ∧ returnScore β X W y < start + ((i.val : ℝ) + 1) * b at hy
    change start + (i.val : ℝ) * b ≤ returnScore β X W z ∧ _ at hz
    linarith only [hy.2, hz.1]
  simpa only [Fintype.card_fin] using
    temporal_cut_loss_from_local_types hβ X W E E hE hE disj hb.le good

/-- The balance band uses the actual normalization of the two child
laws. A mass lower bound in one row automatically transfers to the
other. The bound charges no cardinality of the spatial lattice. -/
theorem temporal_cut_loss_from_balance_band {a : Axis} {n : Side} {β : ℝ}
    (hβ : 0 ≤ β) (X W : Leaf SUtwo a n) {b : ℝ} (hb : 0 ≤ b) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    let c := Real.log (temporalNormalizer β X / temporalNormalizer β W)
    let E := (returnScore β X W) ⁻¹' Set.Icc (c - b) (c + b)
    let p := ∫ z in E, temporalRow β W z ∂μ
    pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
      1 - Real.exp (-(3 * b)) * p ^ 2 := by
  intro μ h c E p
  have hE : MeasurableSet E :=
    (return_score_continuous β X W).measurable measurableSet_Icc
  have good : ∀ q ∈ E ×ˢ E, β * stripContact X W q.1 q.2 ≤ 2 * b := by
    intro q hq
    rw [return_score_cut]
    have hl : returnScore β X W q.1 ≤ c + b := hq.1.2
    have hr : c - b ≤ returnScore β X W q.2 := hq.2.1
    linarith only [hl, hr]
  have cut := temporal_cut_loss_on_event hβ X W (E ×ˢ E) (hE.prod hE)
    (show 0 ≤ 2 * b by positivity) good
  dsimp only at cut
  rw [setIntegral_prod_mul] at cut
  have bm (V : Leaf SUtwo a n) : BM (temporalRow β V) := by
    have eq : temporalRow β V =
        rowDensity μ (fun S T => Slice.weight a β S T 1) h V := by
      funext Y
      exact temporal_row_ground_density β V Y
    rw [eq]
    exact (temporal_kernel_bounds hβ).rowDensity_bm (temporal_kernel_ground hβ).bm V
  have nonneg (Y : Leaf SUtwo a n) : 0 ≤ temporalRow β W Y := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _
  have p0 : 0 ≤ p := integral_nonneg nonneg
  have hp : Real.exp (-b) * p ≤ ∫ y in E, temporalRow β X y ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((bm W).int.const_mul _).integrableOn (bm X).int.integrableOn hE
    intro y hy
    have hl : c - b ≤ returnScore β X W y := hy.1
    rw [temporal_row_return_score hβ X W y]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by change -b ≤ _ - c; linarith))
      (nonneg y)
  apply cut.trans
  apply sub_le_sub_left
  calc
    _ = Real.exp (-(2 * b)) * ((Real.exp (-b) * p) * p) := by
      rw [show -(3*b) = -(2*b) + -b by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp p0)
      (Real.exp_pos _).le

/-- A deterministic local source budget gives a matching cut for
the whole next-slice law. The required budget counts link discrepancy
only on the source collar and has a cutoff-independent constant. -/
theorem temporal_cut_loss_from_source_collar {a : Axis} {n : Side} {β : ℝ}
    (hβ : 0 ≤ β) (X W : Leaf SUtwo a n) (C : Finset (Tile a n))
    (same : ∀ e ∉ C, X e = W e)
    {B : ℝ} (hB : 0 ≤ B)
    (budget : β * (∑ e ∈ C, ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖) ≤ B) :
    let μ := trans n SUtwo a
    let h := top μ (heatR a β)
    pairStep μ (fun V T => Slice.weight a β V T 1) h (fun _ => 1) (X, W) ≤
      1 - Real.exp (-(2 * B)) := by
  classical
  let d := fun e : Tile a n => ‖(lift (X e) : ℍ[ℝ]) - (lift (W e) : ℍ[ℝ])‖
  have hsum : (∑ e ∈ C, d e) = ∑ e, d e := by
    apply Finset.sum_subset (Finset.subset_univ C)
    intro e _ he
    simp [d, same e he]
  have good (Y Z : Leaf SUtwo a n) : β * stripContact X W Y Z ≤ 2 * B := by
    have hcap (e : Tile a n) : ‖(lift (Y e) : ℍ[ℝ]) - (lift (Z e) : ℍ[ℝ])‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans_eq
      rw [lift_norm, lift_norm]
      norm_num
    have hs : |stripContact X W Y Z| ≤ 2 * ∑ e ∈ C, d e := by
      rw [hsum, Finset.mul_sum]
      apply (strip_contact_bound X W Y Z).trans
      exact Finset.sum_le_sum fun e _ =>
        (mul_le_mul_of_nonneg_left (hcap e) (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hβ
    change β * (∑ e ∈ C, d e) ≤ B at budget
    nlinarith only [h, budget]
  have bound := temporal_cut_loss_on_event hβ X W Set.univ MeasurableSet.univ
    (show 0 ≤ 2 * B by positivity) (fun q _ => good q.1 q.2)
  dsimp only at bound
  rw [Measure.restrict_univ, integral_prod_mul, temporal_row_normalized hβ X,
    temporal_row_normalized hβ W, mul_one, mul_one] at bound
  exact bound

end

end Foundations.Substitutions.WilsonTick
