import Foundations.Substitutions.WilsonTick.FieldContinuumUnmatchedTransport
import Foundations.Substitutions.WilsonTick.Chapman
import Foundations.Substitutions.WilsonTick.LongStrip
import Foundations.Substitutions.WilsonTick.ReturnCutLoss
import Mathlib.MeasureTheory.Integral.Layercake

/-! Common mass of the complete Wilson block. The descendant is read
after integrating the original intermediate leaves, so it can match
even when a particular online residual coupling has survived. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X] {μ : Measure X}
  [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

theorem Bounds.kpow_bounds (hk : Bounds k δ) (j : ℕ) :
    Bounds (kpow μ k j) (δ^(j+1)) := by
  have fam := kpow_fam (μ := μ) hk j
  refine ⟨fam.1.stronglyMeasurable,pow_pos hk.pos _,?_,fun x y => (hk.kpow_col (μ := μ) y j).2 x |>.2⟩
  clear fam
  induction j with
  | zero => simpa [kpow] using hk.low
  | succ j ih =>
    intro x y
    change δ^(j+2) ≤ ∫ z, k x z * kpow μ k j z y ∂μ
    have int := ((hk.row_bm x).mul (hk.kpow_col (μ := μ) y j).1).int (μ := μ)
    have h := integral_mono (integrable_const (μ := μ) (δ * δ^(j+1))) int fun z =>
      mul_le_mul (hk.low x z) (ih z y) (pow_nonneg hk.pos.le _) (le_trans hk.pos.le (hk.low x z))
    simpa only [integral_const,probReal_univ,one_smul,pow_succ',Nat.add_assoc] using h

private theorem Bounds.kpow_op_succ (hk : Bounds k δ) {g : X → ℝ}
    (hg : BM g) (j : ℕ) (x : X) :
    op μ (kpow μ k (j+1)) g x = op μ k (op μ (kpow μ k j) g) x := by
  let K := kpow μ k j
  have B := hk.kpow_bounds (μ := μ) j
  let Q := fun p : X × X => k x p.1 * K p.1 p.2 * g p.2
  have xBM : BM (fun p : X × X => k x p.1) := Replica.bm_comp (hk.row_bm x) measurable_fst
  have kBM : BM (fun p : X × X => K p.1 p.2) := ⟨B.meas.measurable,1,fun p => B.abs_le_one _ _⟩
  have gBM : BM (fun p : X × X => g p.2) := Replica.bm_comp hg measurable_snd
  have hQ : BM Q := (xBM.mul kBM).mul gBM
  have swap := integral_integral_swap (f := fun z y => Q (z,y)) (hQ.int (μ := μ.prod μ))
  have left (z : X) :
      (∫ y, Q (z,y) ∂μ) = k x z * ∫ y, K z y * g y ∂μ := by
    unfold Q
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have right (y : X) :
      (∫ z, Q (z,y) ∂μ) = (∫ z, k x z * K z y ∂μ) * g y := by
    change (∫ z, (k x z * K z y) * g y ∂μ) = _
    rw [integral_mul_const]
  simp_rw [left,right] at swap
  exact swap.symm

theorem Ground.kpow_ground (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j : ℕ) :
    Ground μ (kpow μ k j) (l^(j+1)) h := by
  refine ⟨G.bm,G.low,pow_pos G.lam_pos _,?_⟩
  induction j with
  | zero => simpa [kpow] using G.eigen
  | succ j ih =>
    intro x
    rw [hk.kpow_op_succ (μ := μ) G.bm]
    have eq : op μ (kpow μ k j) h = fun y => l^(j+1)*h y := funext ih
    rw [eq]
    unfold op
    have comp (y : X) : k x y * (l^(j+1)*h y) = l^(j+1)*(k x y*h y) := by ring
    simp_rw [comp,integral_const_mul]
    change l^(j+1)*op μ k h x = _
    rw [G.eigen,pow_succ]
    ring

/-- Integrating a complete block of genuine child rows is the
vacuum-normalized transfer iterated through that block. -/
theorem Ground.kpow_ratio_eq_iterate (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (G : Ground μ k l h) (hf : BM f) (j : ℕ) :
    ratio μ (kpow μ k j) h f = (ratio μ k h)^[j+1] f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply' (n := j+1),← ih]
    have hg : BM (fun y => f y*h y) := hf.mul G.bm
    unfold ratio
    rw [(G.kpow_ground hk (j+1)).eigen,G.eigen,hk.kpow_op_succ (μ := μ) hg]
    have Eq (y : X) :
        op μ (kpow μ k j) (fun z => f z*h z) y / op μ (kpow μ k j) h y * h y =
          op μ (kpow μ k j) (fun z => f z*h z) y / l^(j+1) := by
      rw [(G.kpow_ground hk j).eigen]
      field_simp [(G.weight.pos y).ne',G.lam_pos.ne']
    simp_rw [Eq]
    rw [show (op μ k (fun y => op μ (kpow μ k j) (fun z => f z*h z) y/l^(j+1)) x) =
        (op μ k (op μ (kpow μ k j) (fun z => f z*h z)) x) / l^(j+1) by
          unfold op
          simp_rw [← mul_div_assoc,integral_div]]
    field_simp [G.lam_pos.ne',(G.weight.pos x).ne']
    ring

private theorem Bounds.row_common_test (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (x y : X) :
    let f := fun z => if rowDensity μ k h y z ≤ rowDensity μ k h x z then (1 : ℝ) else 0
    BM f ∧ (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      ratio μ k h f x - ratio μ k h f y = 1 - rowCommon μ k h (x,y) := by
  classical
  intro f
  let a := rowDensity μ k h x
  let b := rowDensity μ k h y
  have ab := hk.rowDensity_bm (μ := μ) hh.bm x
  have bb := hk.rowDensity_bm (μ := μ) hh.bm y
  have S : MeasurableSet {z | b z ≤ a z} := measurableSet_le bb.1 ab.1
  have fb : BM f := ⟨measurable_const.piecewise S measurable_const,1,fun z => by
    change |if b z ≤ a z then (1 : ℝ) else 0| ≤ 1
    split <;> norm_num⟩
  have fbounds (z : X) : 0 ≤ f z ∧ f z ≤ 1 := by
    change 0 ≤ (if b z ≤ a z then (1 : ℝ) else 0) ∧ (if b z ≤ a z then (1 : ℝ) else 0) ≤ 1
    split <;> norm_num
  refine ⟨fb,fbounds,?_⟩
  rw [← integral_rowDensity_mul h f x,← integral_rowDensity_mul h f y,
    ← integral_sub ((ab.mul fb).int (μ := μ)) ((bb.mul fb).int (μ := μ)),
    ← hk.row_remainder_mass (μ := μ) hh x y]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change a z*f z-b z*f z = a z-min (a z) (b z)
  change a z*(if b z ≤ a z then 1 else 0) - b z*(if b z ≤ a z then 1 else 0) =
    a z - min (a z) (b z)
  by_cases le : b z ≤ a z
  · simp [le]
  · have less : a z ≤ b z := le_of_not_ge le
    simp [le,min_eq_left less]

/-- Matching after reading the complete block retains every match
already made at an earlier cut. This comparison uses the optimal
common part of the actual block laws. -/
theorem Ground.block_common_ge_first_match (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j : ℕ) (p : X × X) :
    1 - residualWilsonSurvival μ k h (j+1) p ≤ rowCommon μ (kpow μ k j) h p := by
  classical
  let f := fun z =>
    if rowDensity μ (kpow μ k j) h p.2 z ≤ rowDensity μ (kpow μ k j) h p.1 z
      then (1 : ℝ) else 0
  have block := hk.kpow_bounds (μ := μ) j
  obtain ⟨fb,range,eq⟩ := block.row_common_test (μ := μ) G.weight p.1 p.2
  have bounded (x : X × X) : |replicaDifference f x| ≤ 1 := by
    change |f x.1 - f x.2| ≤ 1
    have u : 0 ≤ f x.1 ∧ f x.1 ≤ 1 := range x.1
    have v : 0 ≤ f x.2 ∧ f x.2 ≤ 1 := range x.2
    exact abs_le.mpr ⟨by linarith only [u.1,v.2],
      by linarith only [u.2,v.1]⟩
  have hi := G.physical_discrepancy_le_survival hk fb bounded (j+1) p
  rw [← G.kpow_ratio_eq_iterate hk fb] at hi
  change |ratio μ (kpow μ k j) h f p.1 - ratio μ (kpow μ k j) h f p.2| ≤ _ at hi
  have e : ratio μ (kpow μ k j) h f p.1 - ratio μ (kpow μ k j) h f p.2 =
      1 - rowCommon μ (kpow μ k j) h p := eq
  rw [e,one_mul] at hi
  linarith only [(le_abs_self _).trans hi]


/-- A common descendant at an earlier cut also supplies common mass
at every later cut. This is the Wilson version of extending a matched
Pisot descendant to the end of the block. -/
theorem Ground.block_common_monotone (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (p : X × X) :
    Monotone (fun j => rowCommon μ (kpow μ k j) h p) := by
  classical
  apply monotone_nat_of_le_succ
  intro j
  let f := fun z => if rowDensity μ (kpow μ k (j+1)) h p.2 z ≤
    rowDensity μ (kpow μ k (j+1)) h p.1 z then (1 : ℝ) else 0
  let g := ratio μ k h f
  let P := ratio μ k h
  let L := kpow μ k j
  have B := hk.kpow_bounds (μ := μ) j
  have G' := G.kpow_ground hk j
  obtain ⟨fb,range,eq⟩ := (hk.kpow_bounds (μ := μ) (j+1)).row_common_test
    (μ := μ) G.weight p.1 p.2
  have gb : BM g := hk.ratio_bm G.weight fb
  have bounds (x : X) : 0 ≤ g x ∧ g x ≤ 1 := by
    have int := (hk.rowDensity_bm (μ := μ) G.bm x).int (μ := μ)
    have fInt := ((hk.rowDensity_bm (μ := μ) G.bm x).mul fb).int (μ := μ)
    unfold g
    rw [← integral_rowDensity_mul]
    constructor
    · exact integral_nonneg fun z => mul_nonneg (hk.rowDensity_nonneg G.weight x z) (range z).1
    · rw [← hk.rowDensity_one (μ := μ) G.weight x]
      exact integral_mono fInt int fun z => mul_le_of_le_one_right
        (hk.rowDensity_nonneg G.weight x z) (range z).2
  have diff (z : X × X) : |replicaDifference g z| ≤ 1 := by
    change |g z.1-g z.2| ≤ 1
    exact abs_le.mpr ⟨by linarith only [(bounds z.1).1,(bounds z.2).2],
      by linarith only [(bounds z.1).2,(bounds z.2).1]⟩
  have hi := G'.physical_discrepancy_le_survival B gb diff 1 p
  change |ratio μ L h g p.1 - ratio μ L h g p.2| ≤
    1*(∫ z, residualWilsonPair μ L h p z * 1 ∂(μ.prod μ)) at hi
  simp only [one_mul,mul_one] at hi
  have mass := B.residual_pair_mass (μ := μ) G.weight p
  change (∫ z, residualWilsonPair μ L h p z ∂(μ.prod μ)) = 1-rowCommon μ L h p at mass
  rw [mass] at hi
  have power : ratio μ L h g = ratio μ (kpow μ k (j+1)) h f := by
    unfold L g
    rw [G.kpow_ratio_eq_iterate hk gb,G.kpow_ratio_eq_iterate hk fb]
    exact (Function.iterate_succ_apply (f := P) (n := j+1) (x := f)).symm
  rw [power] at hi
  have e : ratio μ (kpow μ k (j+1)) h f p.1 - ratio μ (kpow μ k (j+1)) h f p.2 =
      1 - rowCommon μ (kpow μ k (j+1)) h p := eq
  rw [e] at hi
  linarith only [(le_abs_self _).trans hi]

private theorem Bounds.kpow_append (hk : Bounds k δ) (m j : ℕ) (x z : X) :
    kpow μ k (m + (j + 1)) x z =
      ∫ y, kpow μ k j x y * kpow μ k m y z ∂μ := by
  have fam : Fam (fun _ : Fin (m + 1) => k) :=
    fun _ => ⟨hk.meas.measurable, hk.abs_le_one⟩
  have h := run_comp (μ := μ) hk fam j x z
  have hc (t : ℕ) : runCons k t (fun _ : Fin (m + 1) => k) = fun _ => k := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [runCons, ih]
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
  rw [hc j.succ] at h
  simpa only [compF_const] using h

/-- Push a boundary density through an entire vacuum-normalized block. -/
def advanceWilsonDensity (μ : Measure X) (k : X → X → ℝ) (h d : X → ℝ)
    (m : ℕ) (z : X) : ℝ :=
  ∫ y, d y * rowDensity μ (kpow μ k m) h y z ∂μ

/-- Gluing two genuine vacuum-normalized blocks gives their complete boundary law. -/
theorem Ground.block_row_glue (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x z : X) :
    advanceWilsonDensity μ k h (rowDensity μ (kpow μ k j) h x) m z =
      rowDensity μ (kpow μ k (m + (j + 1))) h x z := by
  unfold advanceWilsonDensity
  simp_rw [rowDensity, (G.kpow_ground hk j).eigen, (G.kpow_ground hk m).eigen,
    (G.kpow_ground hk (m + (j + 1))).eigen]
  have e (y : X) :
      kpow μ k j x y * h y / (l ^ (j + 1) * h x) *
          (kpow μ k m y z * h z / (l ^ (m + 1) * h y)) =
        (kpow μ k j x y * kpow μ k m y z) *
          (h z / (l ^ (m + (j + 1) + 1) * h x)) := by
    rw [show m + (j + 1) + 1 = j + 1 + (m + 1) by omega, pow_add]
    field_simp [G.lam_pos.ne', (G.weight.pos x).ne', (G.weight.pos y).ne']
    rw [show j + 1 + (m + 1) = (j + 1) + (m + 1) by rfl, pow_add, pow_succ]
    ring
  simp_rw [e, integral_mul_const]
  rw [← hk.kpow_append m j x z]
  ring

theorem Bounds.blockDensity_joint (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ) :
    BM (Function.uncurry (rowDensity μ (kpow μ k m) h)) := by
  obtain ⟨c,hc,hlo⟩ := G.low
  obtain ⟨C,hC⟩ := G.bm.2
  have B := hk.kpow_bounds (μ := μ) m
  have hl : 0 < l ^ (m + 1) := pow_pos G.lam_pos _
  refine ⟨?_, C / (l ^ (m + 1) * c), ?_⟩
  · change Measurable (fun p : X × X => rowDensity μ (kpow μ k m) h p.1 p.2)
    simp_rw [rowDensity, (G.kpow_ground hk m).eigen]
    exact (B.meas.measurable.mul (G.bm.1.comp measurable_snd)).div
      ((G.bm.1.comp measurable_fst).const_mul _)
  · intro ⟨y,z⟩
    change |rowDensity μ (kpow μ k m) h y z| ≤ C / (l ^ (m + 1) * c)
    rw [rowDensity, (G.kpow_ground hk m).eigen, abs_div, abs_mul,
      abs_of_pos (mul_pos hl (G.weight.pos y))]
    calc
      _ ≤ (1 * |h z|) / (l ^ (m + 1) * h y) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (B.abs_le_one y z) (abs_nonneg _)) (mul_pos hl (G.weight.pos y)).le
      _ ≤ |h z| / (l ^ (m + 1) * c) := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hl hc)
          (mul_le_mul_of_nonneg_left (hlo y) hl.le)
      _ ≤ _ := div_le_div_of_nonneg_right (hC z) (mul_pos hl hc).le

private theorem Bounds.advanceWilsonDensity_add (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {f g : X → ℝ} (hf : BM f) (hg : BM g) (m : ℕ) (z : X) :
    advanceWilsonDensity μ k h (fun y => f y + g y) m z =
      advanceWilsonDensity μ k h f m z + advanceWilsonDensity μ k h g m z := by
  have col : BM (fun y => rowDensity μ (kpow μ k m) h y z) :=
    Replica.bm_comp (hk.blockDensity_joint G m) (measurable_id.prodMk measurable_const)
  unfold advanceWilsonDensity
  simp_rw [add_mul]
  exact integral_add (hf.mul col).int (hg.mul col).int

/-- The two sources share the transported old common law and the
overlap newly formed by gluing their two residual laws. This equality
is pointwise in the final boundary and holds for every continuation. -/
theorem Ground.block_common_glue (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y z : X) :
    let L := kpow μ k j
    let c := fun u => min (rowDensity μ L h x u) (rowDensity μ L h y u)
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m z
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m z
    min (rowDensity μ (kpow μ k (m + (j + 1))) h x z)
        (rowDensity μ (kpow μ k (m + (j + 1))) h y z) =
      advanceWilsonDensity μ k h c m z + min r s := by
  intro L c r s
  have B := hk.kpow_bounds (μ := μ) j
  have hx := B.rowDensity_bm (μ := μ) G.bm x
  have hy := B.rowDensity_bm (μ := μ) G.bm y
  have hc : BM c := by
    obtain ⟨C,hC⟩ := hx.2
    refine ⟨hx.1.min hy.1,C,fun u => ?_⟩
    change |min (rowDensity μ L h x u) (rowDensity μ L h y u)| ≤ C
    rw [abs_of_nonneg (le_min (B.rowDensity_nonneg G.weight x u)
      (B.rowDensity_nonneg G.weight y u))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC u))
  have ex : rowDensity μ L h x = fun u => c u + rowRemainder μ L h x y u := by
    funext u
    unfold c rowRemainder
    ring
  have ey : rowDensity μ L h y = fun u => c u + rowRemainder μ L h y x u := by
    funext u
    unfold c rowRemainder
    rw [min_comm (rowDensity μ L h y u)]
    ring
  have rx : BM (rowRemainder μ L h x y) := hx.sub hc
  have ry : BM (rowRemainder μ L h y x) := by
    unfold rowRemainder
    simp_rw [min_comm (rowDensity μ L h y _)]
    exact hy.sub hc
  have left := G.block_row_glue hk j m x z
  have right := G.block_row_glue hk j m y z
  change advanceWilsonDensity μ k h (rowDensity μ L h x) m z = _ at left
  change advanceWilsonDensity μ k h (rowDensity μ L h y) m z = _ at right
  rw [ex, hk.advanceWilsonDensity_add G hc rx] at left
  rw [ey, hk.advanceWilsonDensity_add G hc ry] at right
  rw [← left, ← right]
  simp only [min_add_add_left]
  rfl

private theorem Bounds.advanceWilsonDensity_integrable_joint (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {f : X → ℝ} (hf : BM f) (m : ℕ) :
    Integrable (fun p : X × X => f p.1 * rowDensity μ (kpow μ k m) h p.1 p.2)
      (μ.prod μ) :=
  ((Replica.bm_comp hf measurable_fst).mul (hk.blockDensity_joint G m)).int

/-- Previously matched mass is conserved under every continuation block. -/
theorem Ground.advanceWilsonDensity_mass (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {f : X → ℝ} (hf : BM f) (m : ℕ) :
    (∫ z, advanceWilsonDensity μ k h f m z ∂μ) = ∫ y, f y ∂μ := by
  have i := hk.advanceWilsonDensity_integrable_joint G hf m
  have hn := (hk.kpow_bounds (μ := μ) m).rowDensity_one (μ := μ) (G.kpow_ground hk m).weight
  calc
    _ = ∫ y, ∫ z, f y * rowDensity μ (kpow μ k m) h y z ∂μ ∂μ :=
      (integral_integral_swap (f := fun y z => f y * rowDensity μ (kpow μ k m) h y z) i).symm
    _ = _ := by simp_rw [integral_const_mul, hn, mul_one]

/-- The common mass of a glued block is its old common mass plus
exactly the new overlap of the propagated unmatched laws. -/
theorem Ground.block_common_glue_mass (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) =
      rowCommon μ L h (x,y) + ∫ z, min (r z) (s z) ∂μ := by
  intro L r s
  let c := fun u => min (rowDensity μ L h x u) (rowDensity μ L h y u)
  have B := hk.kpow_bounds (μ := μ) j
  have hx := B.rowDensity_bm (μ := μ) G.bm x
  have hy := B.rowDensity_bm (μ := μ) G.bm y
  have hc : BM c := by
    obtain ⟨C,hC⟩ := hx.2
    refine ⟨hx.1.min hy.1,C,fun u => ?_⟩
    change |min (rowDensity μ L h x u) (rowDensity μ L h y u)| ≤ C
    rw [abs_of_nonneg (le_min (B.rowDensity_nonneg G.weight x u)
      (B.rowDensity_nonneg G.weight y u))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC u))
  have rx : BM (rowRemainder μ L h x y) := hx.sub hc
  have ry : BM (rowRemainder μ L h y x) := by
    unfold rowRemainder
    simp_rw [min_comm (rowDensity μ L h y _)]
    exact hy.sub hc
  unfold rowCommon
  simp_rw [G.block_common_glue hk j m x y]
  rw [integral_add, G.advanceWilsonDensity_mass hk hc]
  · exact (hk.advanceWilsonDensity_integrable_joint G hc m).integral_prod_right
  · exact ((hk.advanceWilsonDensity_integrable_joint G rx m).integral_prod_right).inf
      ((hk.advanceWilsonDensity_integrable_joint G ry m).integral_prod_right)

/-- Best squared-error prediction of the incoming sign from the glued boundary. -/
def wilsonSourcePrediction (r s : ℝ) : ℝ := (r - s) / (r + s)

/-- Unavoidable squared error in reconstructing the incoming sign. -/
def wilsonSourceVariance (r s : ℝ) : ℝ := 4 * r * s / (r + s)

/-- Exact square completion for the two incoming residual laws. The
empty boundary fiber has zero weight and zero error. -/
theorem wilson_source_variance_exact {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (f : ℝ) :
    r * (1 - f)^2 + s * (-1 - f)^2 =
      wilsonSourceVariance r s + (r + s) * (f - wilsonSourcePrediction r s)^2 := by
  by_cases h : r + s = 0
  · have h₁ : r = 0 := by linarith
    have h₂ : s = 0 := by linarith
    simp [h₁,h₂,wilsonSourceVariance]
  · unfold wilsonSourceVariance wilsonSourcePrediction
    field_simp
    ring

/-- Bayes squared loss and common mass agree up to universal factors. -/
theorem wilson_source_variance_bounds {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    2 * min r s ≤ wilsonSourceVariance r s ∧ wilsonSourceVariance r s ≤ 4 * min r s := by
  have aux (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 0 < x + y) :
      2*x ≤ 4*x*y/(x+y) ∧ 4*x*y/(x+y) ≤ 4*x := by
    constructor
    · apply (le_div_iff₀ ht).2
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hxy)]
    · apply (div_le_iff₀ ht).2
      nlinarith only [sq_nonneg x]
  by_cases h : r+s = 0
  · have h₁ : r = 0 := by linarith
    have h₂ : s = 0 := by linarith
    simp [h₁,h₂,wilsonSourceVariance]
  have ht : 0 < r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm h)
  rcases le_total r s with rel|rel
  · simpa only [min_eq_left rel, wilsonSourceVariance] using aux r s hr rel ht
  · rw [min_eq_right rel, wilsonSourceVariance, show 4*r*s = 4*s*r by ring, add_comm r s]
    exact aux s r hs rel (by linarith)

theorem Bounds.advanceWilsonDensity_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {f : X → ℝ} (hf : BM f) (m : ℕ) :
    BM (advanceWilsonDensity μ k h f m) := by
  let F := fun p : X × X => f p.1 * rowDensity μ (kpow μ k m) h p.1 p.2
  have fb : BM F := (Replica.bm_comp hf measurable_fst).mul (hk.blockDensity_joint G m)
  obtain ⟨C,hC⟩ := fb.2
  refine ⟨fb.1.stronglyMeasurable.integral_prod_left'.measurable,C,fun z => ?_⟩
  have hn : ∀ᵐ y ∂μ, ‖F (y,z)‖ ≤ C := Eventually.of_forall fun y => by
    simpa only [Real.norm_eq_abs] using hC (y,z)
  simpa only [advanceWilsonDensity, F, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) hn

private theorem source_variance_integrable {r s : X → ℝ} (hr : BM r) (hs : BM s)
    (hr0 : ∀ z, 0 ≤ r z) (hs0 : ∀ z, 0 ≤ s z) :
    Integrable (fun z => wilsonSourceVariance (r z) (s z)) μ := by
  refine Integrable.mono' (hr.int.const_mul 4) ?_ (Eventually.of_forall fun z => ?_)
  · exact ((((measurable_const.mul hr.1).mul hs.1).div
      (hr.1.add hs.1)).aestronglyMeasurable)
  · have h0 : 0 ≤ wilsonSourceVariance (r z) (s z) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hr0 z)) (hs0 z))
        (add_nonneg (hr0 z) (hs0 z))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact ((wilson_source_variance_bounds (hr0 z) (hs0 z)).2).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))

theorem Bounds.block_residual_bm (hk : Bounds k δ) {h : X → ℝ}
    (hh : Weight h) (x y : X) (j : ℕ) : BM (rowRemainder μ (kpow μ k j) h x y) := by
  let B := hk.kpow_bounds (μ := μ) j
  have hx := B.rowDensity_bm (μ := μ) hh.bm x
  have hy := B.rowDensity_bm (μ := μ) hh.bm y
  unfold rowRemainder
  apply hx.sub
  obtain ⟨C,hC⟩ := hx.2
  refine ⟨hx.1.min hy.1,C,fun z => ?_⟩
  rw [abs_of_nonneg (le_min (B.rowDensity_nonneg hh x z) (B.rowDensity_nonneg hh y z))]
  exact (min_le_left _ _).trans ((le_abs_self _).trans (hC z))

private theorem Ground.advanceWilsonRemainder_nonneg (hk : Bounds k δ) {l : ℝ}
    {h : X → ℝ} (G : Ground μ k l h) (j m : ℕ) (x y z : X) :
    0 ≤ advanceWilsonDensity μ k h (rowRemainder μ (kpow μ k j) h x y) m z := by
  apply integral_nonneg
  intro u
  exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
    ((hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight u z)

/-- The residual incoming label can be predicted from the glued
boundary only up to this variance. Its integral compares to the
actual gain in common mass, over the same two blocks. -/
theorem Ground.block_common_glue_source_variance (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    let gain := rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) - rowCommon μ L h (x,y)
    let error := ∫ z, wilsonSourceVariance (r z) (s z) ∂μ
    2 * gain ≤ error ∧ error ≤ 4 * gain := by
  intro L r s gain error
  have rb : BM r := hk.advanceWilsonDensity_bm G (hk.block_residual_bm (μ := μ) G.weight x y j) m
  have sb : BM s := hk.advanceWilsonDensity_bm G (hk.block_residual_bm (μ := μ) G.weight y x j) m
  have hpos := G.advanceWilsonRemainder_nonneg hk j m
  have hi : Integrable (fun z => wilsonSourceVariance (r z) (s z)) μ :=
    source_variance_integrable rb sb (hpos x y) (hpos y x)
  have hm : Integrable (fun z => min (r z) (s z)) μ := rb.int.inf sb.int
  have eq : gain = ∫ z, min (r z) (s z) ∂μ := by
    dsimp only [gain]
    rw [G.block_common_glue_mass hk j m x y]
    abel
  dsimp only [error]
  rw [eq, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hm.const_mul 2) hi (fun z =>
      (wilson_source_variance_bounds (hpos x y z) (hpos y x z)).1),
    integral_mono hi (hm.const_mul 4) (fun z =>
      (wilson_source_variance_bounds (hpos x y z) (hpos y x z)).2)⟩

omit [Nonempty X] in
/-- The variance belongs to pairs of opposite-source ancestors with
the same terminal boundary. Both factors are actual continuation
rows, and the denominator is the total residual density at that boundary. -/
theorem wilson_source_variance_glued_ancestors
    (h r s : X → ℝ) (m : ℕ) (z : X) :
    let K := rowDensity μ (kpow μ k m) h
    let R := advanceWilsonDensity μ k h r m z
    let S := advanceWilsonDensity μ k h s m z
    wilsonSourceVariance R S =
      4 * (∫ p : X × X, (r p.1 * K p.1 z) * (s p.2 * K p.2 z) ∂(μ.prod μ)) / (R + S) := by
  dsimp only
  rw [integral_prod_mul (fun u => r u * rowDensity μ (kpow μ k m) h u z)
    (fun u => s u * rowDensity μ (kpow μ k m) h u z)]
  unfold wilsonSourceVariance advanceWilsonDensity
  rw [mul_assoc]

/-- A block creates no new coincidence precisely when the far boundary
still determines the incoming residual sign almost everywhere. -/
theorem Ground.block_common_no_gain_iff_source_separated (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) = rowCommon μ L h (x,y) ↔
      ∀ᵐ z ∂μ, r z = 0 ∨ s z = 0 := by
  intro L r s
  have rb : BM r := hk.advanceWilsonDensity_bm G (hk.block_residual_bm (μ := μ) G.weight x y j) m
  have sb : BM s := hk.advanceWilsonDensity_bm G (hk.block_residual_bm (μ := μ) G.weight y x j) m
  have hpos := G.advanceWilsonRemainder_nonneg hk j m
  rw [G.block_common_glue_mass hk j m x y]
  change _ + (∫ z, min (r z) (s z) ∂μ) = _ ↔ _
  have hi : Integrable (fun z => min (r z) (s z)) μ := rb.int.inf sb.int
  rw [add_eq_left, integral_eq_zero_iff_of_nonneg (fun z => le_min (hpos x y z) (hpos y x z)) hi]
  change (∀ᵐ z ∂μ, min (r z) (s z) = 0) ↔ _
  apply Filter.eventually_congr
  filter_upwards with z
  constructor
  · intro e
    rcases le_total (r z) (s z) with h | h
    · exact Or.inl ((min_eq_left h).symm.trans e)
    · exact Or.inr ((min_eq_right h).symm.trans e)
  · intro e
    rcases e with e|e
    · rw [e]
      exact min_eq_left (hpos y x z)
    · rw [e]
      exact min_eq_right (hpos x y z)

/-- The missed source mass at either sign is at most twice the common
density. The formulas also hold on an empty boundary fiber. -/
private theorem source_error_le_common {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * (1 - wilsonSourcePrediction r s) ≤ 2 * min r s ∧
      s * (1 + wilsonSourcePrediction r s) ≤ 2 * min r s := by
  by_cases h : r+s = 0
  · have r0 : r = 0 := by linarith
    have s0 : s = 0 := by linarith
    simp [r0,s0]
  have e₁ : r * (1 - wilsonSourcePrediction r s) = wilsonSourceVariance r s / 2 := by
    unfold wilsonSourcePrediction wilsonSourceVariance
    field_simp
    ring
  have e₂ : s * (1 + wilsonSourcePrediction r s) = wilsonSourceVariance r s / 2 := by
    unfold wilsonSourcePrediction wilsonSourceVariance
    field_simp
    ring
  rw [e₁,e₂]
  have le := (wilson_source_variance_bounds hr hs).2
  exact ⟨by linarith,by linarith⟩

/-- Coverage by bounded-cost paths need only capture a fraction of
the product of the two residual endpoint laws. The rest of the pairs
place no requirement on the paths or their costs. -/
theorem source_coverage_forces_overlap {r s : X → ℝ} (hr : BM r) (hs : BM s)
    (r0 : ∀ x, 0 ≤ r x) (s0 : ∀ x, 0 ≤ s x) {m α C : ℝ}
    (hrm : (∫ x, r x ∂μ) = m) (hsm : (∫ x, s x ∂μ) = m) (hm : 0 < m)
    (E : Set (X × X)) (hE : MeasurableSet E)
    (cover : α*m^2 ≤ ∫ p in E, r p.1 * s p.2 ∂(μ.prod μ))
    (paths : ∀ p ∈ E, 1 - wilsonSourcePrediction (r p.2) (s p.2) ≤
      Real.exp C * (1 - wilsonSourcePrediction (r p.1) (s p.1))) :
    α*m / (Real.exp C + 1) ≤ ∫ x, min (r x) (s x) ∂μ := by
  let g x := min (r x) (s x)
  let K (p : X × X) := r p.1 * s p.2
  let L (p : X × X) := g p.1 * s p.2
  let R (p : X × X) := r p.1 * g p.2
  have hi : Integrable g μ := hr.int.inf hs.int
  have e₀ : 0 ≤ Real.exp C := (Real.exp_pos C).le
  have point (p : X × X) :
      E.indicator K p ≤ Real.exp C * L p + R p := by
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp]
      have h := mul_le_mul_of_nonneg_left (paths p hp) (mul_nonneg (r0 p.1) (s0 p.2))
      have a := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (source_error_le_common (r0 p.1) (s0 p.1)).1 (s0 p.2)) e₀
      have b := mul_le_mul_of_nonneg_left
        (source_error_le_common (r0 p.2) (s0 p.2)).2 (r0 p.1)
      dsimp only [K,L,R,g]
      nlinarith only [h,a,b]
    · rw [Set.indicator_of_notMem hp]
      exact add_nonneg (mul_nonneg e₀ (mul_nonneg (le_min (r0 _) (s0 _)) (s0 _)))
        (mul_nonneg (r0 _) (le_min (r0 _) (s0 _)))
  have iL : Integrable L (μ.prod μ) := hi.mul_prod hs.int
  have iR : Integrable R (μ.prod μ) := hr.int.mul_prod hi
  have hiK : Integrable K (μ.prod μ) := hr.int.mul_prod hs.int
  have H : (∫ p, E.indicator K p ∂(μ.prod μ)) ≤
      ∫ p, Real.exp C * L p + R p ∂(μ.prod μ) :=
    integral_mono (hiK.indicator hE) ((iL.const_mul (Real.exp C)).add iR) point
  rw [integral_indicator hE, integral_add (iL.const_mul _) iR, integral_const_mul,
    show (∫ p, L p ∂(μ.prod μ)) = (∫ x, g x ∂μ) * m by
      unfold L
      rw [integral_prod_mul g s, hsm],
    show (∫ p, R p ∂(μ.prod μ)) = m * (∫ x, g x ∂μ) by
      unfold R
      rw [integral_prod_mul r g, hrm]] at H
  have h := cover.trans H
  apply (div_le_iff₀ (by positivity : 0 < Real.exp C + 1)).2
  change α*m ≤ (∫ x, g x ∂μ) * (Real.exp C + 1)
  apply le_of_mul_le_mul_right _ hm
  nlinarith only [h]

/-- A measured covering of opposite-source endpoint pairs supplies a
fractional loss of the old residual mass under the real glued block. -/
theorem Ground.block_common_gain_of_coverage (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X) (E : Set (X × X)) (hE : MeasurableSet E)
    (α C : ℝ) :
    let L := kpow μ k j
    let rest := 1 - rowCommon μ L h (x,y)
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    let P := fun z => wilsonSourcePrediction (r z) (s z)
    0 < rest →
    α*rest^2 ≤ (∫ p in E, r p.1 * s p.2 ∂(μ.prod μ)) →
    (∀ p ∈ E, 1-P p.2 ≤ Real.exp C * (1-P p.1)) →
    α*rest / (Real.exp C + 1) ≤
      rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L rest r s P live cover paths
  have rx := hk.block_residual_bm (μ := μ) G.weight x y j
  have ry := hk.block_residual_bm (μ := μ) G.weight y x j
  have hr : BM r := hk.advanceWilsonDensity_bm G rx m
  have hs : BM s := hk.advanceWilsonDensity_bm G ry m
  have hrm : (∫ z, r z ∂μ) = rest := by
    rw [G.advanceWilsonDensity_mass hk rx]
    exact (hk.kpow_bounds (μ := μ) j).row_remainder_mass G.weight x y
  have hsm : (∫ z, s z ∂μ) = rest := by
    rw [G.advanceWilsonDensity_mass hk ry, (hk.kpow_bounds (μ := μ) j).row_remainder_mass G.weight]
    dsimp only [rest,rowCommon]
    simp_rw [min_comm]
    rfl
  have hpos := G.advanceWilsonRemainder_nonneg hk j m
  have drop := source_coverage_forces_overlap hr hs (hpos x y) (hpos y x) hrm hsm
    live E hE cover paths
  rw [G.block_common_glue_mass hk j m x y]
  linarith only [drop]

/-- Pair the two incoming residual laws, then take the common child
law of each pair of parents. Integrating those matches produces a
common physical law. The pairing measure can be singular. -/
theorem Ground.mixed_row_common_lower (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ) {a b : X → ℝ}
    (π : Measure (X × X)) [IsProbabilityMeasure π] {mass : ℝ} (mass0 : 0 ≤ mass)
    (left : ∀ z, mass * (∫ p, rowDensity μ (kpow μ k m) h p.1 z ∂π) =
      advanceWilsonDensity μ k h a m z)
    (right : ∀ z, mass * (∫ p, rowDensity μ (kpow μ k m) h p.2 z ∂π) =
      advanceWilsonDensity μ k h b m z) :
    mass * (∫ p, rowCommon μ (kpow μ k m) h p ∂π) ≤
      ∫ z, min (advanceWilsonDensity μ k h a m z) (advanceWilsonDensity μ k h b m z) ∂μ := by
  let T := rowDensity μ (kpow μ k m) h
  let A := fun w : (X × X) × X => T w.1.1 w.2
  let B := fun w : (X × X) × X => T w.1.2 w.2
  let F := fun w : (X × X) × X => min (A w) (B w)
  have jb := hk.blockDensity_joint G m
  have aBM : BM A := Replica.bm_comp jb (measurable_fst.fst.prodMk measurable_snd)
  have bBM : BM B := Replica.bm_comp jb (measurable_fst.snd.prodMk measurable_snd)
  have iF : Integrable F (π.prod μ) := (aBM.int (μ := π.prod μ)).inf bBM.int
  have zint (z : X) : Integrable (fun p => F (p,z)) π :=
    ((Replica.bm_comp aBM (measurable_id.prodMk measurable_const)).int (μ := π)).inf
      (Replica.bm_comp bBM (measurable_id.prodMk measurable_const)).int
  have bound (z : X) : (∫ p, F (p,z) ∂π) ≤ min (∫ p, A (p,z) ∂π) (∫ p, B (p,z) ∂π) :=
    le_min
      (integral_mono (zint z) (Replica.bm_comp aBM (measurable_id.prodMk measurable_const)).int
        (fun _ => min_le_left _ _))
      (integral_mono (zint z) (Replica.bm_comp bBM (measurable_id.prodMk measurable_const)).int
        (fun _ => min_le_right _ _))
  have right_int : Integrable
      (fun z => min (advanceWilsonDensity μ k h a m z) (advanceWilsonDensity μ k h b m z)) μ := by
    simp_rw [← left, ← right]
    exact (aBM.int (μ := π.prod μ)).integral_prod_right.const_mul mass |>.inf
      ((bBM.int (μ := π.prod μ)).integral_prod_right.const_mul mass)
  have I : (∫ z, mass * (∫ p, F (p,z) ∂π) ∂μ) ≤ _ :=
    integral_mono (iF.integral_prod_right.const_mul mass) right_int (fun z => by
      rw [← left z, ← right z, ← mul_min_of_nonneg _ _ mass0]
      exact mul_le_mul_of_nonneg_left (bound z) mass0)
  rw [integral_const_mul, integral_integral_swap (f := fun z p => F (p,z)) iF.swap] at I
  exact I

/-- The exact gain after gluing is at least the average child match
of any pairing of the unmatched parents. -/
theorem Ground.block_common_gain_of_parent_matching (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j m : ℕ) (x y : X)
    (π : Measure (X × X)) [IsProbabilityMeasure π] :
    let L := kpow μ k j
    let rest := 1 - rowCommon μ L h (x,y)
    let a := rowRemainder μ L h x y
    let b := rowRemainder μ L h y x
    0 ≤ rest →
    (∀ z, rest * (∫ p, rowDensity μ (kpow μ k m) h p.1 z ∂π) =
      advanceWilsonDensity μ k h a m z) →
    (∀ z, rest * (∫ p, rowDensity μ (kpow μ k m) h p.2 z ∂π) =
      advanceWilsonDensity μ k h b m z) →
    rest * (∫ p, rowCommon μ (kpow μ k m) h p ∂π) ≤
      rowCommon μ (kpow μ k (m + (j + 1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L rest a b rest0 l r
  have H := G.mixed_row_common_lower hk m π rest0 l r
  rw [G.block_common_glue_mass hk j m x y]
  linarith only [H]

/-- Two opposite-source parents are matched by using the same middle
of their reciprocal Wilson bridge. The reward is the common weight
of the two orientations of that endpoint pair. -/
theorem Ground.reciprocal_bridge_overlap (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symmetric : ∀ x y, k x y = k y x)
    {a b : X → ℝ} (ha : BM a) (hb : BM b) :
    (∫ p : X × X, min (a p.1 * rowDensity μ (kpow μ k 1) h p.1 p.2)
      (b p.2 * rowDensity μ (kpow μ k 1) h p.2 p.1) ∂(μ.prod μ)) ≤
    ∫ z, min (advanceWilsonDensity μ k h a 0 z) (advanceWilsonDensity μ k h b 0 z) ∂μ := by
  let ν := μ.prod μ
  let R := rowDensity μ k h
  let U (t : (X × X) × X) := (a t.1.1 * R t.1.1 t.2) * R t.2 t.1.2
  let V (t : (X × X) × X) := (b t.1.2 * R t.1.2 t.2) * R t.2 t.1.1
  let F (t : (X × X) × X) := min (U t) (V t)
  have joint : BM (Function.uncurry R) := hk.blockDensity_joint G 0
  have uBM : BM U :=
    ((Replica.bm_comp ha measurable_fst.fst).mul
      (Replica.bm_comp joint (measurable_fst.fst.prodMk measurable_snd))).mul
        (Replica.bm_comp joint (measurable_snd.prodMk measurable_fst.snd))
  have vBM : BM V :=
    ((Replica.bm_comp hb measurable_fst.snd).mul
      (Replica.bm_comp joint (measurable_fst.snd.prodMk measurable_snd))).mul
        (Replica.bm_comp joint (measurable_snd.prodMk measurable_fst.fst))
  have IF : Integrable F (ν.prod μ) := (uBM.int (μ := ν.prod μ)).inf vBM.int
  have cols (z : X) :
      BM (fun x => R x z) := Replica.bm_comp joint (measurable_id.prodMk measurable_const)
  have forward (z : X) : (∫ p, U (p,z) ∂ν) = advanceWilsonDensity μ k h a 0 z := by
    change (∫ p : X × X, (a p.1 * R p.1 z) * R z p.2 ∂ν) = _
    rw [integral_prod_mul (fun x => a x * R x z) (R z)]
    unfold R
    rw [hk.rowDensity_one G.weight, mul_one]
    rfl
  have reverse (z : X) : (∫ p, V (p,z) ∂ν) = advanceWilsonDensity μ k h b 0 z := by
    change (∫ p : X × X, (b p.2 * R p.2 z) * R z p.1 ∂ν) = _
    simp_rw [mul_comm (_ * R _ z)]
    rw [integral_prod_mul (R z) (fun x => b x * R x z)]
    unfold R
    rw [hk.rowDensity_one G.weight, one_mul]
    rfl
  have pt (z : X) : (∫ p, F (p,z) ∂ν) ≤
      min (advanceWilsonDensity μ k h a 0 z) (advanceWilsonDensity μ k h b 0 z) := by
    rw [← forward z, ← reverse z]
    have iu : Integrable (fun p => U (p,z)) ν :=
      (Replica.bm_comp uBM (measurable_id.prodMk measurable_const)).int
    have iv : Integrable (fun p => V (p,z)) ν :=
      (Replica.bm_comp vBM (measurable_id.prodMk measurable_const)).int
    exact le_min (integral_mono (iu.inf iv) iu (fun _ => min_le_left _ _))
      (integral_mono (iu.inf iv) iv (fun _ => min_le_right _ _))
  have J : (∫ z, ∫ p, F (p,z) ∂ν ∂μ) ≤
      ∫ z, min (advanceWilsonDensity μ k h a 0 z) (advanceWilsonDensity μ k h b 0 z) ∂μ :=
    integral_mono IF.integral_prod_right
      ((hk.advanceWilsonDensity_bm G ha 0).int.inf (hk.advanceWilsonDensity_bm G hb 0).int) pt
  rw [← integral_integral_swap (f := fun p z => F (p,z)) IF] at J
  have middle (p : X × X) :
      (∫ z, F (p,z) ∂μ) =
        min (a p.1 * rowDensity μ (kpow μ k 1) h p.1 p.2)
          (b p.2 * rowDensity μ (kpow μ k 1) h p.2 p.1) := by
    let f := fun z => k p.1 z * k z p.2
    let c := a p.1 * (h p.2 / (l^2 * h p.1))
    let d := b p.2 * (h p.1 / (l^2 * h p.2))
    have fu (z : X) : U (p,z) = c * f z := by
      unfold U c f R
      rw [mul_assoc, G.rowDensity_two_step]
      ring
    have fv (z : X) : V (p,z) = d * f z := by
      unfold V d f R
      rw [mul_assoc, G.rowDensity_two_step]
      rw [symmetric p.2 z, symmetric z p.1]
      ring
    have f0 (z : X) : 0 ≤ f z :=
      mul_nonneg (hk.pos.le.trans (hk.low _ _)) (hk.pos.le.trans (hk.low _ _))
    change (∫ z, min (U (p,z)) (V (p,z)) ∂μ) = _
    have mn (z : X) : min (c * f z) (d * f z) = min c d * f z := by
      exact (min_mul_of_nonneg _ _ (f0 z)).symm
    simp_rw [fu,fv,mn,integral_const_mul]
    have e₁ : a p.1 * rowDensity μ (kpow μ k 1) h p.1 p.2 = c * ∫ z, f z ∂μ := by
      rw [rowDensity, (G.kpow_ground hk 1).eigen]
      change a p.1 * ((∫ z, f z ∂μ) * h p.2 / (l^2 * h p.1)) = _
      unfold c
      ring
    have e₂ : b p.2 * rowDensity μ (kpow μ k 1) h p.2 p.1 = d * ∫ z, f z ∂μ := by
      rw [rowDensity, (G.kpow_ground hk 1).eigen]
      change b p.2 * ((∫ z, k p.2 z * k z p.1 ∂μ) * h p.1 / (l^2 * h p.2)) = _
      have rr : (∫ z, k p.2 z * k z p.1 ∂μ) = ∫ z, f z ∂μ := by
        apply integral_congr_ae
        filter_upwards with z
        unfold f
        rw [symmetric p.2 z, symmetric z p.1, mul_comm]
      rw [rr]
      unfold d
      ring
    rw [e₁,e₂, ← min_mul_of_nonneg _ _ (integral_nonneg f0)]
  simpa only [middle] using J

/-- On the actual two remainders, the reciprocal bridge flow is
new common mass in the extended block. -/
theorem Ground.block_common_gain_of_reciprocal_bridges (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (j : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    (∫ p : X × X, min (r p.1 * rowDensity μ (kpow μ k 1) h p.1 p.2)
      (s p.2 * rowDensity μ (kpow μ k 1) h p.2 p.1) ∂(μ.prod μ)) ≤
      rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  intro L r s
  have hflow := G.reciprocal_bridge_overlap hk symm
    (hk.block_residual_bm (μ := μ) G.weight x y j)
    (hk.block_residual_bm (μ := μ) G.weight y x j)
  have hglue := G.block_common_glue_mass hk j 0 x y
  dsimp only at hglue
  rw [Nat.zero_add] at hglue
  rw [hglue]
  linarith only [hflow]

/-- In vacuum coordinates the reciprocal match is a reversible flow
between the two incoming source densities. The middle has already been
integrated and contributes no independent matching factor. -/
theorem Ground.reciprocal_bridge_flow_balance (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (x y : X) (a b : ℝ) :
    min (a * rowDensity μ (kpow μ k 1) h x y)
        (b * rowDensity μ (kpow μ k 1) h y x) =
      (h x * h y / l^2 * kpow μ k 1 x y) * min (a / (h x)^2) (b / (h y)^2) := by
  have rev : kpow μ k 1 y x = kpow μ k 1 x y := by
    change (∫ z, k y z * k z x ∂μ) = ∫ z, k x z * k z y ∂μ
    apply integral_congr_ae
    filter_upwards with z
    rw [symm y z, symm z x, mul_comm]
  let S := h x * h y / l^2 * kpow μ k 1 x y
  have s0 : 0 ≤ S := mul_nonneg
    (div_nonneg (mul_nonneg (G.weight.pos x).le (G.weight.pos y).le) (sq_nonneg _))
    ((hk.kpow_bounds (μ := μ) 1).pos.le.trans ((hk.kpow_bounds (μ := μ) 1).low x y))
  change _ = S * min _ _
  rw [mul_min_of_nonneg _ _ s0, rowDensity, rowDensity, (G.kpow_ground hk 1).eigen,
    (G.kpow_ground hk 1).eigen, rev]
  congr 1 <;> unfold S <;>
    field_simp [G.lam_pos.ne', (G.weight.pos x).ne', (G.weight.pos y).ne']

/-- Reversal holds for the complete integrated block, not just for
one Wilson row. -/
theorem Bounds.kpow_reversible (hk : Bounds k δ)
    (symm : ∀ x y, k x y = k y x) (m : ℕ) (x y : X) :
    kpow μ k m x y = kpow μ k m y x := by
  induction m generalizing x y with
  | zero => exact symm x y
  | succ j ih =>
    have e : kpow μ k (j+1) y x =
        ∫ z, kpow μ k j y z * k z x ∂μ := by
      have h := hk.kpow_append (μ := μ) 0 j y x
      rw [Nat.zero_add] at h
      exact h
    rw [e]
    change (∫ z, k x z * kpow μ k j z y ∂μ) = _
    apply integral_congr_ae
    filter_upwards with z
    rw [ih z y, symm x z, mul_comm]

private theorem Bounds.reciprocal_blocks_compose (hk : Bounds k δ) (m : ℕ) :
    kpow μ (kpow μ k m) 1 = kpow μ k (m + (m+1)) := by
  funext x y
  exact (hk.kpow_append m m x y).symm

/-- At any positive block depth, reversing the two complete blocks
matches their physical middle. The old residual laws supply the
endpoint weights. -/
theorem Ground.block_common_gain_of_reciprocal_blocks (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let K := kpow μ k (m + (m+1))
    (∫ p : X × X, min (r p.1 * rowDensity μ K h p.1 p.2)
      (s p.2 * rowDensity μ K h p.2 p.1) ∂(μ.prod μ)) ≤
      rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L r s K
  have gr := G.kpow_ground hk m
  have kb := hk.kpow_bounds (μ := μ) m
  have hflow := gr.reciprocal_bridge_overlap kb (hk.kpow_reversible symm m)
    (hk.block_residual_bm (μ := μ) G.weight x y j)
    (hk.block_residual_bm (μ := μ) G.weight y x j)
  rw [hk.reciprocal_blocks_compose m] at hflow
  rw [G.block_common_glue_mass hk j m x y]
  change _ ≤ rowCommon μ L h (x,y) +
    (∫ z, min (advanceWilsonDensity μ k h r m z) (advanceWilsonDensity μ k h s m z) ∂μ) - _
  have hf : (∫ p : X × X, min (r p.1 * rowDensity μ K h p.1 p.2)
      (s p.2 * rowDensity μ K h p.2 p.1) ∂(μ.prod μ)) ≤
      ∫ z, min (advanceWilsonDensity μ k h r m z) (advanceWilsonDensity μ k h s m z) ∂μ := hflow
  linarith only [hf]

/-- The endpoint flow of two reciprocal blocks, in vacuum coordinates. -/
theorem Ground.reciprocal_block_flow_balance (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (m : ℕ) (x y : X) (a b : ℝ) :
    let K := kpow μ k (m + (m+1))
    min (a * rowDensity μ K h x y) (b * rowDensity μ K h y x) =
      (h x * h y / (l^(m+1))^2 * K x y) * min (a / (h x)^2) (b / (h y)^2) := by
  have e := (G.kpow_ground hk m).reciprocal_bridge_flow_balance (hk.kpow_bounds m)
    (hk.kpow_reversible symm m) x y a b
  rw [hk.reciprocal_blocks_compose m] at e
  exact e

/-- The reversible endpoint law of two equal slabs in vacuum coordinates.
Its total mass is the squared norm of the vacuum. -/
def reciprocalVacuumSlabLaw (μ : Measure X) (k : X → X → ℝ) (l : ℝ)
    (h : X → ℝ) (m : ℕ) : Measure (X × X) :=
  (μ.prod μ).withDensity (fun p => ENNReal.ofReal
    (h p.1 * h p.2 / (l^(m+1))^2 * kpow μ k (m + (m+1)) p.1 p.2))

/-- Reciprocal matching is exactly the vacuum-weighted flow of bridges
between the two families at each common likelihood threshold,
integrated over those thresholds. Thus geometric coverage concerns
ordinary endpoint sets for a reversible slab. -/
theorem Ground.reciprocal_block_flow_level_sets (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (m : ℕ) {a b : X → ℝ} (ha : BM a) (hb : BM b)
    (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) :
    let K := kpow μ k (m + (m+1))
    let ν := reciprocalVacuumSlabLaw μ k l h m
    (∫ p : X × X, min (a p.1 * rowDensity μ K h p.1 p.2)
      (b p.2 * rowDensity μ K h p.2 p.1) ∂(μ.prod μ)) =
      ∫ t in Set.Ioi (0 : ℝ), ν.real {p | t < a p.1 / (h p.1)^2 ∧ t < b p.2 / (h p.2)^2} := by
  intro K ν
  let W (p : X × X) := h p.1 * h p.2 / (l^(m+1))^2 * K p.1 p.2
  let f (p : X × X) := min (a p.1 / (h p.1)^2) (b p.2 / (h p.2)^2)
  have B := hk.kpow_bounds (μ := μ) (m + (m+1))
  have w0 (p : X × X) : 0 ≤ W p :=
    mul_nonneg (div_nonneg (mul_nonneg (G.weight.pos _).le (G.weight.pos _).le) (sq_nonneg _))
      (B.pos.le.trans (B.low _ _))
  have wK : BM (Function.uncurry K) := ⟨B.meas.measurable,1,fun p => B.abs_le_one _ _⟩
  have wB : BM W := by
    have h₁ := (Replica.bm_comp G.bm measurable_fst).mul (Replica.bm_comp G.bm measurable_snd)
    simpa only [W,Function.uncurry,div_eq_mul_inv] using (h₁.mul (BM.const ((l^(m+1))^2)⁻¹)).mul wK
  have ft (g : X → ℝ) (hg : BM g) : BM (fun x => g x / (h x)^2) := by
    obtain ⟨c,hc,hc'⟩ := G.low
    obtain ⟨C,hC⟩ := hg.2
    refine ⟨hg.1.div (G.bm.1.pow_const _), C/c^2, fun x => ?_⟩
    rw [abs_div,abs_of_nonneg (sq_nonneg (h x))]
    exact (div_le_div_of_nonneg_right (hC x) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hC x)) (sq_pos_of_pos hc)
        ((sq_le_sq₀ hc.le (G.weight.pos x).le).2 (hc' x)))
  have f0 (p : X × X) : 0 ≤ f p :=
    le_min (div_nonneg (a0 _) (sq_nonneg _)) (div_nonneg (b0 _) (sq_nonneg _))
  have fb : BM f := by
    have aB := Replica.bm_comp (ft a ha) (φ := fun p : X × X => p.1) measurable_fst
    have bB := Replica.bm_comp (ft b hb) (φ := fun p : X × X => p.2) measurable_snd
    obtain ⟨C,hC⟩ := aB.2
    refine ⟨aB.1.min bB.1,C,fun p => ?_⟩
    rw [abs_of_nonneg (f0 p)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC p))
  have : IsFiniteMeasure ν := by
    constructor
    change ((μ.prod μ).withDensity (fun p => ENNReal.ofReal (W p))) Set.univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (wB.int (μ := μ.prod μ))
        (Eventually.of_forall w0)]
    exact ENNReal.ofReal_lt_top
  have wf : (∫ p, f p ∂ν) = ∫ p, W p * f p ∂(μ.prod μ) := by
    change (∫ p, f p ∂((μ.prod μ).withDensity (fun p => ENNReal.ofReal (W p)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul wB.1.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    simp_rw [ENNReal.toReal_ofReal (w0 _),smul_eq_mul]
  have eq : (∫ p, min (a p.1 * rowDensity μ K h p.1 p.2)
      (b p.2 * rowDensity μ K h p.2 p.1) ∂(μ.prod μ)) = ∫ p, f p ∂ν := by
    rw [wf]
    apply integral_congr_ae
    filter_upwards with p
    exact G.reciprocal_block_flow_balance hk symm m p.1 p.2 (a p.1) (b p.2)
  rw [eq]
  have fi : Integrable f ν := by
    obtain ⟨C,hC⟩ := fb.2
    exact Integrable.of_bound fb.1.aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC p)
  have layer : (∫ p, f p ∂ν) = ∫ t in Set.Ioi (0 : ℝ), ν.real {p | t < f p} :=
    fi.integral_eq_integral_meas_lt (Eventually.of_forall f0)
  rw [layer]
  have sets (t : ℝ) : {p | t < f p} =
      {p | t < a p.1 / (h p.1)^2 ∧ t < b p.2 / (h p.2)^2} :=
    Set.ext fun p => (show t < min (a p.1 / (h p.1)^2) (b p.2 / (h p.2)^2) ↔
      t < a p.1 / (h p.1)^2 ∧ t < b p.2 / (h p.2)^2 from lt_min_iff)
  simp_rw [sets]

/-- The vacuum two-end measure is the stationary initial weight
followed by the genuine row of the complete double slab. -/
theorem Ground.reciprocal_slab_stationary_density (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (m : ℕ) :
    let K := kpow μ k (m+(m+1))
    reciprocalVacuumSlabLaw μ k l h m =
      (μ.prod μ).withDensity (fun p => ENNReal.ofReal ((h p.1)^2 * rowDensity μ K h p.1 p.2)) := by
  intro K
  unfold reciprocalVacuumSlabLaw
  congr 1
  funext p
  apply congrArg ENNReal.ofReal
  change h p.1 * h p.2 / (l^(m+1))^2 * K p.1 p.2 = (h p.1)^2 * rowDensity μ K h p.1 p.2
  unfold rowDensity
  have e := (G.kpow_ground hk (m+(m+1))).eigen p.1
  change op μ K h p.1 = l^(m+(m+1)+1) * h p.1 at e
  rw [e, show m+(m+1)+1 = (m+1)*2 by omega, pow_mul]
  field_simp [(G.weight.pos p.1).ne', G.lam_pos.ne']

/-- The flow between two endpoint sets is their stationary transition
weight at twice the block depth, in vacuum units. -/
theorem Ground.reciprocal_slab_rectangle (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    reciprocalVacuumSlabLaw μ k l h m (A ×ˢ B) =
      ENNReal.ofReal (∫ x in A, (h x)^2 *
        (∫ y in B, rowDensity μ (kpow μ k (m+(m+1))) h x y ∂μ) ∂μ) := by
  let K := kpow μ k (m+(m+1))
  let R := rowDensity μ K h
  let W (p : X × X) := (h p.1)^2 * R p.1 p.2
  have wBM : BM W := by
    have p := Replica.bm_comp G.bm (φ := fun p : X × X => p.1) measurable_fst
    simpa only [W,R,pow_two,Function.uncurry] using
      (p.mul p).mul (hk.blockDensity_joint G (m+(m+1)))
  have w0 (p : X × X) : 0 ≤ W p :=
    mul_nonneg (sq_nonneg _)
      ((hk.kpow_bounds (μ := μ) (m+(m+1))).rowDensity_nonneg (G.kpow_ground hk (m+(m+1))).weight p.1 p.2)
  rw [G.reciprocal_slab_stationary_density hk m, withDensity_apply _ (hA.prod hB),
    ← ofReal_integral_eq_lintegral_ofReal (wBM.int (μ := μ.prod μ)).integrableOn
      (Eventually.of_forall w0), ← integral_indicator (hA.prod hB)]
  apply congrArg ENNReal.ofReal
  rw [integral_prod _ ((wBM.int (μ := μ.prod μ)).indicator (hA.prod hB)), ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, ← integral_indicator hB, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hx, hy, W, R, K]
  · rw [Set.indicator_of_notMem hx]
    simp [Set.indicator, hx]

/-- Common-mass gain from crossing the two normalized residual
families at a shared level of the reversible slab. -/
theorem Ground.block_common_gain_of_level_set_flow (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let ν := reciprocalVacuumSlabLaw μ k l h m
    (∫ t in Set.Ioi (0 : ℝ), ν.real
      {p | t < r p.1 / (h p.1)^2 ∧ t < s p.2 / (h p.2)^2}) ≤
      rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L r s ν
  have hr := hk.block_residual_bm (μ := μ) G.weight x y j
  have hs := hk.block_residual_bm (μ := μ) G.weight y x j
  have layer := G.reciprocal_block_flow_level_sets hk symm m hr hs
    (fun _ => sub_nonneg.mpr (min_le_left _ _)) (fun _ => sub_nonneg.mpr (min_le_left _ _))
  exact layer.symm.le.trans (G.block_common_gain_of_reciprocal_blocks hk symm j m x y)

/-- Both ends of the reciprocal slab carry the same vacuum law.
Consequently the level-set coverage can be measured in one
stationary geometry, with no change of endpoint normalization. -/
theorem Ground.reciprocal_slab_marginals (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (m : ℕ) :
    let ν := reciprocalVacuumSlabLaw μ k l h m
    let ρ := μ.withDensity (fun x => ENNReal.ofReal ((h x)^2))
    ν.map Prod.fst = ρ ∧ ν.map Prod.snd = ρ := by
  intro ν ρ
  let j := m+(m+1)
  let K := kpow μ k j
  have GK := G.kpow_ground hk j
  have BK := hk.kpow_bounds (μ := μ) j
  have hi : Integrable (fun x => (h x)^2) μ := G.sq_bm.int
  have measureρ (A : Set X) (hA : MeasurableSet A) :
      ρ A = ENNReal.ofReal (∫ x in A, (h x)^2 ∂μ) := by
    unfold ρ
    rw [withDensity_apply _ hA]
    exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Eventually.of_forall fun x => sq_nonneg (h x))).symm
  constructor
  · ext A hA
    rw [Measure.map_apply measurable_fst hA, measureρ A hA,
      show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set X) by ext p; simp,
      G.reciprocal_slab_rectangle hk m hA MeasurableSet.univ]
    apply congrArg ENNReal.ofReal
    change (∫ x in A, (h x)^2 * (∫ y in Set.univ, rowDensity μ K h x y ∂μ) ∂μ) = _
    have e (x : X) : (∫ y, rowDensity μ K h x y ∂μ) = 1 :=
      BK.rowDensity_one (μ := μ) GK.weight x
    rw [Measure.restrict_univ]
    simp_rw [e,mul_one]
  · ext A hA
    rw [Measure.map_apply measurable_snd hA, measureρ A hA,
      show Prod.snd ⁻¹' A = (Set.univ : Set X) ×ˢ A by ext p; simp,
      G.reciprocal_slab_rectangle hk m MeasurableSet.univ hA]
    apply congrArg ENNReal.ofReal
    let f : X → ℝ := A.indicator (fun _ => 1)
    have fb : BM f := ⟨measurable_const.indicator hA,1,fun x => by
      by_cases he : x ∈ A <;> simp [f,he]⟩
    have e (x : X) : (∫ y in A, rowDensity μ K h x y ∂μ) = ratio μ K h f x := by
      rw [← integral_indicator hA, ← integral_rowDensity_mul]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ A <;> simp [f,hy]
    change (∫ x in Set.univ, (h x)^2 * (∫ y in A, rowDensity μ K h x y ∂μ) ∂μ) = _
    rw [Measure.restrict_univ, ← integral_indicator hA]
    simp_rw [e]
    rw [GK.stationary BK (hk.kpow_reversible (μ := μ) symm j) fb]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [f,hx]

/-- Mass assigned to a common reference chart. Fractional assignment
allows overlapping charts without counting any parent twice. -/
def chartWeight (μ : Measure X) {I : Type*} (chart : I → X → ℝ)
    (a : X → ℝ) (i : I) : ℝ :=
  ∫ x, chart i x * a x ∂μ

/-- A common child density assembled from the mass of both parent
laws at each reference chart. -/
def anchorCommonChild (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    {I : Type*} [Fintype I] (chart : I → X → ℝ) (anchor : I → X) (cost : I → ℝ)
    (a b : X → ℝ) (z : X) : ℝ :=
  ∑ i, cost i * min (chartWeight μ chart a i) (chartWeight μ chart b i) *
    rowDensity μ k h (anchor i) z

/-- The shared law is dominated by the actual propagated left law.
The chart can depend on the incoming geometry, but its assignment
is made before either child is sampled. -/
theorem Ground.anchorCommonChild_le_left (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (anchor : I → X) (cost : I → ℝ)
    (cb : ∀ i, BM (chart i)) (c0 : ∀ i x, 0 ≤ chart i x)
    (sums : ∀ x, ∑ i, chart i x = 1) (k0 : ∀ i, 0 ≤ cost i)
    (cover : ∀ i x z, 0 < chart i x →
      cost i * rowDensity μ k h (anchor i) z ≤ rowDensity μ k h x z)
    {a b : X → ℝ} (ha : BM a) (a0 : ∀ x, 0 ≤ a x) (z : X) :
    anchorCommonChild μ k h chart anchor cost a b z ≤ advanceWilsonDensity μ k h a 0 z := by
  classical
  let R x := rowDensity μ k h x z
  have rBM : BM R := Replica.bm_comp (hk.blockDensity_joint G 0)
    (φ := fun x : X => (x,z)) (measurable_id.prodMk measurable_const)
  let P (i : I) x := chart i x * a x
  have pb (i : I) : BM (P i) := (cb i).mul ha
  have pi (i : I) : Integrable (fun x => P i x * R x) μ := ((pb i).mul rBM).int
  have key (i : I) :
      cost i * min (chartWeight μ chart a i) (chartWeight μ chart b i) * R (anchor i) ≤
        ∫ x, P i x * R x ∂μ := by
    have hr := hk.rowDensity_nonneg (μ := μ) G.weight (anchor i) z
    calc
      _ ≤ (cost i * R (anchor i)) * chartWeight μ chart a i := by
        rw [show (cost i * R (anchor i)) * chartWeight μ chart a i =
          cost i * chartWeight μ chart a i * R (anchor i) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (k0 i)) hr
      _ ≤ _ := by
        unfold chartWeight
        change (cost i * R (anchor i)) * (∫ x, P i x ∂μ) ≤ _
        rw [← integral_const_mul]
        apply integral_mono ((pb i).int.const_mul _) (pi i)
        intro x
        by_cases hc : chart i x = 0
        · simp [P,hc]
        · have ht := lt_of_le_of_ne (c0 i x) (Ne.symm hc)
          change (cost i * R (anchor i)) * P i x ≤ P i x * R x
          rw [mul_comm (cost i * R (anchor i)) (P i x)]
          exact mul_le_mul_of_nonneg_left (cover i x z ht) (mul_nonneg (c0 i x) (a0 x))
  unfold anchorCommonChild advanceWilsonDensity
  calc
    _ ≤ ∑ i, ∫ x, P i x * R x ∂μ := Finset.sum_le_sum fun i _ => key i
    _ = ∫ x, a x * rowDensity μ (kpow μ k 0) h x z ∂μ := by
      rw [← integral_finsetSum Finset.univ (fun i _ => pi i)]
      apply integral_congr_ae
      filter_upwards with x
      simp only [P,R,kpow,mul_assoc, ← Finset.sum_mul, sums, one_mul]

private theorem Ground.reference_chart_mass_le_child_overlap (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (anchor : I → X) (cost : I → ℝ)
    (cb : ∀ i, BM (chart i)) (c0 : ∀ i x, 0 ≤ chart i x)
    (sums : ∀ x, ∑ i, chart i x = 1) (k0 : ∀ i, 0 ≤ cost i)
    (cover : ∀ i x z, 0 < chart i x →
      cost i * rowDensity μ k h (anchor i) z ≤ rowDensity μ k h x z)
    {r s : X → ℝ} (hr : BM r) (hs : BM s)
    (rin : ∀ p, 0 ≤ r p) (sin : ∀ p, 0 ≤ s p) :
    (∑ i, cost i * min (chartWeight μ chart r i) (chartWeight μ chart s i)) ≤
      ∫ z,min (advanceWilsonDensity μ k h r 0 z) (advanceWilsonDensity μ k h s 0 z) ∂μ := by
  let d := anchorCommonChild μ k h chart anchor cost r s
  have h₁ := G.anchorCommonChild_le_left hk chart anchor cost cb c0 sums k0 cover hr rin (b := s)
  have h₂ := G.anchorCommonChild_le_left hk chart anchor cost cb c0 sums k0 cover hs sin (b := r)
  change ∀ z, anchorCommonChild μ k h chart anchor cost s r z ≤
    advanceWilsonDensity μ k h s 0 z at h₂
  simp only [anchorCommonChild,min_comm (chartWeight μ chart s _)] at h₂
  have point (z : X) : d z ≤
      min (advanceWilsonDensity μ k h r 0 z) (advanceWilsonDensity μ k h s 0 z) :=
    le_min (h₁ z) (h₂ z)
  have term_int (i : I) : Integrable
      (fun z => cost i * min (chartWeight μ chart r i) (chartWeight μ chart s i) *
        rowDensity μ k h (anchor i) z) μ :=
    ((hk.rowDensity_bm G.bm (anchor i)).int (μ := μ)).const_mul _
  have di : Integrable d μ := integrable_finsetSum Finset.univ fun i _ => term_int i
  have hBound : (∫ z, d z ∂μ) ≤
      ∫ z, min (advanceWilsonDensity μ k h r 0 z) (advanceWilsonDensity μ k h s 0 z) ∂μ :=
    integral_mono di
      ((hk.advanceWilsonDensity_bm G hr 0).int.inf (hk.advanceWilsonDensity_bm G hs 0).int) point
  have total : (∫ z, d z ∂μ) = ∑ i, cost i * min (chartWeight μ chart r i) (chartWeight μ chart s i) := by
    unfold d anchorCommonChild
    rw [integral_finsetSum Finset.univ (fun j _ => term_int j)]
    simp_rw [integral_const_mul, hk.rowDensity_one (μ := μ) G.weight, mul_one]
  rwa [total] at hBound

/-- The chartwise matching weight is a gain in the complete block. -/
theorem Ground.block_gain_of_reference_charts (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (anchor : I → X) (cost : I → ℝ)
    (cb : ∀ i, BM (chart i)) (c0 : ∀ i x, 0 ≤ chart i x)
    (sums : ∀ x, ∑ i, chart i x = 1) (k0 : ∀ i, 0 ≤ cost i)
    (cover : ∀ i x z, 0 < chart i x →
      cost i * rowDensity μ k h (anchor i) z ≤ rowDensity μ k h x z)
    (j : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    (∑ i, cost i * min (chartWeight μ chart r i) (chartWeight μ chart s i)) ≤
      rowCommon μ (kpow μ k (j+1)) h (x,y) - rowCommon μ L h (x,y) := by
  intro L r s
  have hr := hk.block_residual_bm (μ := μ) G.weight x y j
  have hs := hk.block_residual_bm (μ := μ) G.weight y x j
  have hBound := G.reference_chart_mass_le_child_overlap hk chart anchor cost cb c0 sums k0 cover hr hs
    (fun p => sub_nonneg.mpr (min_le_left _ _)) (fun p => sub_nonneg.mpr (min_le_left _ _))
  have glue := G.block_common_glue_mass hk j 0 x y
  dsimp only at glue
  rw [Nat.zero_add] at glue
  rw [glue]
  change _ ≤ rowCommon μ L h (x,y) + (∫ z, min (advanceWilsonDensity μ k h r 0 z)
    (advanceWilsonDensity μ k h s 0 z) ∂μ) - rowCommon μ L h (x,y)
  linarith only [hBound]


/-- Pushing an already-owned residual law to a re-cut and taking one
more child reads the same native history as one larger block. -/
theorem Ground.advance_recut_then_child (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    {f : X → ℝ} (hf : BM f) (m : ℕ) (z : X) :
    advanceWilsonDensity μ k h (advanceWilsonDensity μ k h f m) 0 z =
      advanceWilsonDensity μ k h f (m+1) z := by
  let T := rowDensity μ (kpow μ k m) h
  let R := fun y => rowDensity μ k h y z
  let F (p : X × X) := f p.1 * T p.1 p.2 * R p.2
  have rb : BM R := Replica.bm_comp (G.row_joint_bm hk)
    (measurable_id.prodMk measurable_const)
  have fi : Integrable F (μ.prod μ) :=
    (((Replica.bm_comp hf measurable_fst).mul (hk.blockDensity_joint G m)).mul
      (Replica.bm_comp rb measurable_snd)).int
  calc
    _ = ∫ y, ∫ x, F (x,y) ∂μ ∂μ := by
      unfold advanceWilsonDensity
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (∫ x,f x*T x y ∂μ)*R y = ∫ x,(f x*T x y)*R y ∂μ
        rw [integral_mul_const]
    _ = ∫ x, ∫ y, F (x,y) ∂μ ∂μ := (integral_integral_swap fi).symm
    _ = _ := by
      unfold advanceWilsonDensity
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change (∫ y,f x*T x y*R y ∂μ) =
          f x * rowDensity μ (kpow μ k (m+1)) h x z
        simp_rw [mul_assoc]
        rw [integral_const_mul]
        have e := G.block_row_glue hk m 0 x z
        simp only [zero_add] at e
        exact congrArg (f x * ·) e


/-- Charge all chart matches at the actual re-cut of the original
unmatched branches. Previously removed descendants are absent from
both chart budgets, and the chart partition spends each remaining
parent exactly once. -/
theorem Ground.block_gain_of_recut_reference_charts (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (anchor : I → X) (cost : I → ℝ)
    (cb : ∀ i, BM (chart i)) (c0 : ∀ i x, 0 ≤ chart i x)
    (sums : ∀ x, ∑ i, chart i x = 1) (k0 : ∀ i, 0 ≤ cost i)
    (cover : ∀ i x z, 0 < chart i x →
      cost i * rowDensity μ k h (anchor i) z ≤ rowDensity μ k h x z)
    (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    (∑ i, cost i * min (chartWeight μ chart r i) (chartWeight μ chart s i)) ≤
      rowCommon μ (kpow μ k ((m+1)+(j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L r s
  have ha := hk.block_residual_bm (μ := μ) G.weight x y j
  have hb := hk.block_residual_bm (μ := μ) G.weight y x j
  have hr : BM r := hk.advanceWilsonDensity_bm G ha m
  have hs : BM s := hk.advanceWilsonDensity_bm G hb m
  have loss := G.reference_chart_mass_le_child_overlap hk chart anchor cost cb c0 sums k0 cover hr hs
    (G.advanceWilsonRemainder_nonneg hk j m x y) (G.advanceWilsonRemainder_nonneg hk j m y x)
  have left (z : X) : advanceWilsonDensity μ k h r 0 z =
      advanceWilsonDensity μ k h (rowRemainder μ L h x y) (m+1) z :=
    G.advance_recut_then_child hk ha m z
  have right (z : X) : advanceWilsonDensity μ k h s 0 z =
      advanceWilsonDensity μ k h (rowRemainder μ L h y x) (m+1) z :=
    G.advance_recut_then_child hk hb m z
  change _ ≤ ∫ z, min (advanceWilsonDensity μ k h r 0 z)
    (advanceWilsonDensity μ k h s 0 z) ∂μ at loss
  simp_rw [left,right] at loss
  rw [G.block_common_glue_mass hk j (m+1) x y]
  linarith only [loss]

private theorem sum_chartWeight {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (cb : ∀ i, BM (chart i))
    (sums : ∀ x, ∑ i, chart i x = 1) {f : X → ℝ} (hf : BM f) :
    ∑ i, chartWeight μ chart f i = ∫ x, f x ∂μ := by
  unfold chartWeight
  rw [← integral_finsetSum Finset.univ (fun i _ => ((cb i).mul hf).int)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.sum_mul, sums, one_mul]

/-- The exact amount lost by forgetting the fine position inside a
reference chart. It is the old residual mass less half of the signed
chart discrepancy. This is the chart version of the comparable-row
cancellation used in the Pisot decay argument. -/
theorem Bounds.block_chart_overlap_eq_discrepancy (hk : Bounds k δ)
    {h : X → ℝ} (hh : Weight h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (cb : ∀ i, BM (chart i))
    (sums : ∀ x, ∑ i, chart i x = 1) (j : ℕ) (x y : X) :
    let L := kpow μ k j
    let r := rowRemainder μ L h x y
    let s := rowRemainder μ L h y x
    let Δ := fun z => rowDensity μ L h x z - rowDensity μ L h y z
    (∑ i, min (chartWeight μ chart r i) (chartWeight μ chart s i)) =
      (1 - rowCommon μ L h (x,y)) - (∑ i, |chartWeight μ chart Δ i|)/2 := by
  intro L r s Δ
  let mass := 1 - rowCommon μ L h (x,y)
  have hr : BM r := hk.block_residual_bm (μ := μ) hh x y j
  have hs : BM s := hk.block_residual_bm (μ := μ) hh y x j
  have B := hk.kpow_bounds (μ := μ) j
  have mr : (∫ z, r z ∂μ) = mass := B.row_remainder_mass hh x y
  have ms : (∫ z, s z ∂μ) = mass := by
    rw [show (∫ z, s z ∂μ) = 1 - rowCommon μ L h (y,x) from B.row_remainder_mass hh y x]
    unfold mass rowCommon
    simp_rw [min_comm (rowDensity μ L h y _)]
  have diff (i : I) : chartWeight μ chart r i - chartWeight μ chart s i =
      chartWeight μ chart Δ i := by
    unfold chartWeight
    rw [← integral_sub ((cb i).mul hr).int ((cb i).mul hs).int]
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [r,s,Δ,rowRemainder]
    rw [min_comm (rowDensity μ L h y z)]
    ring
  have part (i : I) :
      min (chartWeight μ chart r i) (chartWeight μ chart s i) =
        (chartWeight μ chart r i + chartWeight μ chart s i - |chartWeight μ chart Δ i|)/2 := by
    rw [← diff i]
    rcases le_total (chartWeight μ chart r i) (chartWeight μ chart s i) with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [part]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_chartWeight chart cb sums hr,sum_chartWeight chart cb sums hs,mr,ms]
  change _ = mass - _
  ring


/-- At a delayed re-cut, the already removed part is the same on
both sides and disappears from the signed chart reads. The match
paid by the original residual branches is their old mass minus
the signed discrepancy at the actual later cut. -/
theorem Ground.recut_chart_overlap_eq_discrepancy (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {I : Type*} [Fintype I]
    (chart : I → X → ℝ) (cb : ∀ i, BM (chart i))
    (sums : ∀ x, ∑ i, chart i x = 1) (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let L' := kpow μ k (m+(j+1))
    let r := advanceWilsonDensity μ k h (rowRemainder μ L h x y) m
    let s := advanceWilsonDensity μ k h (rowRemainder μ L h y x) m
    let Δ := fun z => rowDensity μ L' h x z - rowDensity μ L' h y z
    (∑ i, min (chartWeight μ chart r i) (chartWeight μ chart s i)) =
      (1 - rowCommon μ L h (x,y)) - (∑ i, |chartWeight μ chart Δ i|)/2 := by
  intro L L' r s Δ
  let A := rowDensity μ L h x
  let B := rowDensity μ L h y
  let a := rowRemainder μ L h x y
  let b := rowRemainder μ L h y x
  let c := fun z => min (A z) (B z)
  let rest := 1 - rowCommon μ L h (x,y)
  have ha : BM a := hk.block_residual_bm (μ := μ) G.weight x y j
  have hb : BM b := hk.block_residual_bm (μ := μ) G.weight y x j
  have hA : BM A := ((hk.kpow_bounds (μ := μ) j).rowDensity_bm G.bm x)
  have hB : BM B := ((hk.kpow_bounds (μ := μ) j).rowDensity_bm G.bm y)
  have hc : BM c := by
    obtain ⟨M,hm⟩ := hA.2
    refine ⟨hA.1.min hB.1,M,fun z => ?_⟩
    have row := (hk.kpow_bounds (μ := μ) j).rowDensity_nonneg (μ := μ) G.weight
    rw [abs_of_nonneg (le_min (row x z) (row y z))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hm z))
  have addA : A = fun z => a z+c z := by
    funext z
    dsimp [a,A,B,c,rowRemainder]
    ring
  have addB : B = fun z => b z+c z := by
    funext z
    dsimp [b,A,B,c,rowRemainder]
    rw [min_comm (rowDensity μ L h y z)]
    ring
  have diff (z : X) : r z - s z = Δ z := by
    have e := G.block_row_glue hk j m x z
    have f := G.block_row_glue hk j m y z
    change advanceWilsonDensity μ k h A m z = _ at e
    change advanceWilsonDensity μ k h B m z = _ at f
    rw [addA,hk.advanceWilsonDensity_add G ha hc] at e
    rw [addB,hk.advanceWilsonDensity_add G hb hc] at f
    change r z + _ = rowDensity μ L' h x z at e
    change s z + _ = rowDensity μ L' h y z at f
    dsimp [Δ]
    linarith only [e,f]
  have hr : BM r := hk.advanceWilsonDensity_bm G ha m
  have hs : BM s := hk.advanceWilsonDensity_bm G hb m
  have mr : (∫ z, r z ∂μ) = rest :=
    (G.advanceWilsonDensity_mass hk ha m).trans ((hk.kpow_bounds (μ := μ) j).row_remainder_mass G.weight x y)
  have ms : (∫ z, s z ∂μ) = rest := by
    have e := (G.advanceWilsonDensity_mass hk hb m).trans
      ((hk.kpow_bounds (μ := μ) j).row_remainder_mass G.weight y x)
    have e' : (∫ z,s z ∂μ) = 1-rowCommon μ L h (y,x) := e
    rw [e']
    unfold rest rowCommon
    simp_rw [min_comm (rowDensity μ L h y _)]
  have hd (i : I) : chartWeight μ chart r i - chartWeight μ chart s i =
      chartWeight μ chart Δ i := by
    unfold chartWeight
    rw [← integral_sub ((cb i).mul hr).int ((cb i).mul hs).int]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change chart i z * r z - chart i z * s z = chart i z * Δ z
      rw [← diff z, mul_sub]
  have part (i : I) :
      min (chartWeight μ chart r i) (chartWeight μ chart s i) =
        (chartWeight μ chart r i + chartWeight μ chart s i - |chartWeight μ chart Δ i|)/2 := by
    rw [← hd i]
    rcases le_total (chartWeight μ chart r i) (chartWeight μ chart s i) with h | h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [part]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_chartWeight chart cb sums hr,sum_chartWeight chart cb sums hs,mr,ms]
  change _ = rest - _
  ring

/-- Lift a chosen child subdensity to the native parent-child path.
The fraction of a child retained is its share of the actual
propagated incoming density. -/
def wilsonRecutLift (μ : Measure X) (k : X → X → ℝ) (h a c : X → ℝ)
    (m : ℕ) (y z : X) : ℝ :=
  (a y * rowDensity μ (kpow μ k m) h y z) *
    (c z / advanceWilsonDensity μ k h a m z)

theorem Ground.recut_lift_child (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    {a c : X → ℝ} {m : ℕ} (ha : BM a) (hc : BM c) (a0 : ∀ y, 0 ≤ a y)
    (c0 : ∀ z, 0 ≤ c z) (sub : ∀ z, c z ≤ advanceWilsonDensity μ k h a m z) :
    BM (Function.uncurry (wilsonRecutLift μ k h a c m)) ∧
      (∀ y z, 0 ≤ wilsonRecutLift μ k h a c m y z ∧
        wilsonRecutLift μ k h a c m y z ≤ a y * rowDensity μ (kpow μ k m) h y z) ∧
      (∀ z, (∫ y, wilsonRecutLift μ k h a c m y z ∂μ) = c z) := by
  let T := rowDensity μ (kpow μ k m) h
  let A := advanceWilsonDensity μ k h a m
  let w := fun z => c z / A z
  have az (z) : 0 ≤ A z := (c0 z).trans (sub z)
  have w0 (z) : 0 ≤ w z := div_nonneg (c0 z) (az z)
  have w1 (z) : w z ≤ 1 := by
    rcases (az z).eq_or_lt with eq | pos
    · change c z / A z ≤ 1
      rw [← eq, div_zero]
      norm_num
    · exact (div_le_one pos).mpr (sub z)
  have wb : BM w := by
    refine ⟨hc.1.div (hk.advanceWilsonDensity_bm G ha m).1, 1, fun z => ?_⟩
    rw [abs_of_nonneg (w0 z)]
    exact w1 z
  have tb : BM (Function.uncurry T) := hk.blockDensity_joint G m
  refine ⟨((Replica.bm_comp ha measurable_fst).mul tb).mul
    (Replica.bm_comp wb measurable_snd), ?_, ?_⟩
  · intro y z
    have n : 0 ≤ a y * T y z := mul_nonneg (a0 y)
      ((hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight y z)
    exact ⟨mul_nonneg n (w0 z), mul_le_of_le_one_right n (w1 z)⟩
  · intro z
    change (∫ y, (a y * T y z) * w z ∂μ) = c z
    rw [integral_mul_const]
    change A z * w z = c z
    rcases (az z).eq_or_lt with eq | pos
    · rw [← eq, zero_mul]
      exact le_antisymm (c0 z) ((sub z).trans_eq eq.symm)
    · unfold w
      field_simp [pos.ne']

/-- Re-cut a completed block at its actual intermediate states.
The common descendant law lifts into both original residual path
laws, with the same terminal density and the exact mass gain.
Thus any upper bound on matching before re-cutting must also bound
the match realized after re-cutting. -/
theorem Ground.block_common_recut_lift (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X) :
    let L := kpow μ k j
    let T := rowDensity μ (kpow μ k m) h
    let a := rowRemainder μ L h x y
    let b := rowRemainder μ L h y x
    let c := fun z => min (advanceWilsonDensity μ k h a m z)
      (advanceWilsonDensity μ k h b m z)
    let left := wilsonRecutLift μ k h a c m
    let right := wilsonRecutLift μ k h b c m
    BM (Function.uncurry left) ∧ BM (Function.uncurry right) ∧
      (∀ p z, 0 ≤ left p z ∧ left p z ≤ a p * T p z ∧
              0 ≤ right p z ∧ right p z ≤ b p * T p z) ∧
      (∀ z, (∫ p, left p z ∂μ) = c z ∧ (∫ p, right p z ∂μ) = c z) ∧
      (∫ z, c z ∂μ) = rowCommon μ (kpow μ k (m + (j+1))) h (x,y) -
        rowCommon μ L h (x,y) := by
  intro L T a b c left right
  have ha : BM a := hk.block_residual_bm (μ := μ) G.weight x y j
  have hb : BM b := hk.block_residual_bm (μ := μ) G.weight y x j
  have a0 (p) : 0 ≤ a p := sub_nonneg.mpr (min_le_left _ _)
  have b0 (p) : 0 ≤ b p := sub_nonneg.mpr (min_le_left _ _)
  have hc : BM c := by
    have h₁ := hk.advanceWilsonDensity_bm G ha m
    have h₂ := hk.advanceWilsonDensity_bm G hb m
    have c0 (z) : 0 ≤ c z := le_min (G.advanceWilsonRemainder_nonneg hk j m x y z)
      (G.advanceWilsonRemainder_nonneg hk j m y x z)
    obtain ⟨K, hK⟩ := h₁.2
    refine ⟨h₁.1.min h₂.1, K, fun z => ?_⟩
    rw [abs_of_nonneg (c0 z)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hK z))
  have c0 (z) : 0 ≤ c z := le_min (G.advanceWilsonRemainder_nonneg hk j m x y z)
    (G.advanceWilsonRemainder_nonneg hk j m y x z)
  obtain ⟨bl, pl, il⟩ := G.recut_lift_child hk ha hc a0 c0 (fun _ => min_le_left _ _)
  obtain ⟨br, pr, ir⟩ := G.recut_lift_child hk hb hc b0 c0 (fun _ => min_le_right _ _)
  refine ⟨bl, br, fun p z => ⟨(pl p z).1, (pl p z).2, (pr p z).1, (pr p z).2⟩,
    fun z => ⟨il z, ir z⟩, ?_⟩
  have e := G.block_common_glue_mass hk j m x y
  change rowCommon μ (kpow μ k (m + (j+1))) h (x,y) =
    rowCommon μ L h (x,y) + ∫ z, c z ∂μ at e
  linarith only [e]


/-- Two native ancestors joined on the same actual child. The
backward choices are independent only conditional on that child. -/
def wilsonRecutJoin (μ : Measure X) (k : X → X → ℝ) (h a b c : X → ℝ)
    (m : ℕ) (z : X) (pq : X × X) : ℝ :=
  wilsonRecutLift μ k h a c m pq.1 z *
    wilsonRecutLift μ k h b c m pq.2 z / c z

/-- Joining on the child preserves each of the two lifted path
densities exactly. This includes the zero-common-mass fibers. -/
theorem Ground.recut_join_ancestry (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    {a b c : X → ℝ} {m : ℕ} (ha : BM a) (hb : BM b) (hc : BM c)
    (a0 : ∀ p, 0 ≤ a p) (b0 : ∀ p, 0 ≤ b p) (c0 : ∀ z, 0 ≤ c z)
    (left : ∀ z, c z ≤ advanceWilsonDensity μ k h a m z)
    (right : ∀ z, c z ≤ advanceWilsonDensity μ k h b m z) (z : X) :
    let J := wilsonRecutJoin μ k h a b c m z
    (∀ p, (∫ q, J (p,q) ∂μ) = wilsonRecutLift μ k h a c m p z) ∧
    (∀ q, (∫ p, J (p,q) ∂μ) = wilsonRecutLift μ k h b c m q z) ∧
    (∫ pq, J pq ∂(μ.prod μ)) = c z := by
  intro J
  have L := G.recut_lift_child hk ha hc a0 c0 left
  have R := G.recut_lift_child hk hb hc b0 c0 right
  let f := fun p => wilsonRecutLift μ k h a c m p z
  let g := fun q => wilsonRecutLift μ k h b c m q z
  have fi : (∫ p, f p ∂μ) = c z := L.2.2 z
  have gi : (∫ q, g q ∂μ) = c z := R.2.2 z
  rcases (c0 z).eq_or_lt with zero | pos
  · have cz : c z = 0 := zero.symm
    simp [J, wilsonRecutJoin, wilsonRecutLift, cz]
  · refine ⟨fun p => ?_, fun q => ?_, ?_⟩
    · change (∫ q, (f p * g q) / c z ∂μ) = f p
      rw [integral_div, integral_const_mul, gi, mul_div_cancel_right₀ _ pos.ne']
    · change (∫ p, (f p * g q) / c z ∂μ) = g q
      rw [integral_div, integral_mul_const, fi, mul_comm, mul_div_cancel_right₀ _ pos.ne']
    · change (∫ pq : X × X, (f pq.1 * g pq.2) / c z ∂μ.prod μ) = c z
      rw [integral_div, integral_prod_mul f g, fi, gi, mul_div_cancel_right₀ _ pos.ne']


/-- Separation of two original blocks is inherited by their actual
re-cut branches with the correct mass scaling. If two normalized
branches of mass at least t have a common continuation of size d,
the original residual rows gain at least t*d. -/
theorem Ground.block_common_gain_of_recut_branches (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j m : ℕ) (x y : X)
    {f g : X → ℝ} (hf : BM f) (hg : BM g) {t : ℝ} (t0 : 0 ≤ t)
    (left : ∀ p, t * f p ≤ rowRemainder μ (kpow μ k j) h x y p)
    (right : ∀ p, t * g p ≤ rowRemainder μ (kpow μ k j) h y x p) :
    t * (∫ z, min (advanceWilsonDensity μ k h f m z)
      (advanceWilsonDensity μ k h g m z) ∂μ) ≤
      rowCommon μ (kpow μ k (m + (j+1))) h (x,y) -
        rowCommon μ (kpow μ k j) h (x,y) := by
  let T := rowDensity μ (kpow μ k m) h
  let a := rowRemainder μ (kpow μ k j) h x y
  let b := rowRemainder μ (kpow μ k j) h y x
  have aBM : BM a := hk.block_residual_bm (μ := μ) G.weight x y j
  have bBM : BM b := hk.block_residual_bm (μ := μ) G.weight y x j
  have tb := hk.blockDensity_joint G m
  have t0' (p z) : 0 ≤ T p z :=
    (hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight p z
  have advance (u v : X → ℝ) (hu : BM u) (hv : BM v) (hle : ∀ p, t*u p ≤ v p) (z : X) :
      t * advanceWilsonDensity μ k h u m z ≤ advanceWilsonDensity μ k h v m z := by
    have col : BM (T · z) := Replica.bm_comp tb (measurable_id.prodMk measurable_const)
    unfold advanceWilsonDensity
    rw [← integral_const_mul]
    refine integral_mono ((hu.mul col).int.const_mul _) (hv.mul col).int (fun p => ?_)
    change t * (u p * T p z) ≤ v p * T p z
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle p) (t0' p z)
  have H := integral_mono (μ := μ)
    (((hk.advanceWilsonDensity_bm G hf m).int.inf (hk.advanceWilsonDensity_bm G hg m).int).const_mul t)
    ((hk.advanceWilsonDensity_bm G aBM m).int.inf (hk.advanceWilsonDensity_bm G bBM m).int)
    (fun z => by
      change t * min (advanceWilsonDensity μ k h f m z) (advanceWilsonDensity μ k h g m z) ≤
        min (advanceWilsonDensity μ k h a m z) (advanceWilsonDensity μ k h b m z)
      rw [mul_min_of_nonneg _ _ t0]
      exact min_le_min (advance f a hf aBM left z) (advance g b hg bBM right z))
  rw [integral_const_mul] at H
  change t * (∫ z, min (advanceWilsonDensity μ k h f m z) (advanceWilsonDensity μ k h g m z) ∂μ) ≤
    ∫ z, min (advanceWilsonDensity μ k h a m z) (advanceWilsonDensity μ k h b m z) ∂μ at H
  rw [G.block_common_glue_mass hk j m x y]
  simpa only [add_sub_cancel_left] using H

/-- A normalized density has a finite packing capacity on a shared
probability carrier. This bound counts actual descendant laws and
is independent of the number of charts used to describe that carrier. -/
theorem separated_density_family_card {I : Type*} [DecidableEq I]
    (S : Finset I) (f : I → X → ℝ) {M : ℝ} (Mpos : 0 < M)
    (fb : ∀ i ∈ S, BM (f i))
    (f0 : ∀ i ∈ S, ∀ p, 0 ≤ f i p) (cap : ∀ i ∈ S, ∀ p, f i p ≤ M)
    (mass : ∀ i ∈ S, (∫ p, f i p ∂μ) = 1)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (∫ p, min (f i p) (f j p) ∂μ) ≤ 1 / (2*M)) :
    (S.card : ℝ) ≤ 2*M := by
  let F := fun p => ∑ i ∈ S, f i p
  let N : ℝ := S.card
  have bF : BM F := by
    refine ⟨Finset.measurable_sum _ (fun i hi => (fb i hi).1), N*M, fun p => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun i hi => f0 i hi p)]
    exact (Finset.sum_le_sum fun i hi => cap i hi p).trans_eq (by simp [N, nsmul_eq_mul])
  have mF : (∫ p, F p ∂μ) = N := by
    unfold F
    rw [integral_finsetSum _ (fun i hi => (fb i hi).int)]
    exact (Finset.sum_congr rfl mass).trans (by simp [N, nsmul_eq_mul])
  have nz : N^2 ≤ ∫ p, F p * F p ∂μ := by
    have h : 0 ≤ ∫ p, (F p-N)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have expand (p) : (F p-N)^2 = (F p * F p - (2*N)*F p) + N^2 := by ring
    simp_rw [expand] at h
    rw [integral_add
      (f := fun p => F p * F p - (2*N)*F p)
      (((bF.mul bF).int).sub (bF.int.const_mul _)) (integrable_const _),
      integral_sub (f := fun p => F p * F p) (g := fun p => (2*N)*F p)
        (bF.mul bF).int (bF.int.const_mul _),
      integral_const_mul, mF, integral_const, probReal_univ, one_smul] at h
    nlinarith only [h]
  have term (i j) (hi : i ∈ S) (hj : j ∈ S) :
      (∫ p, f i p * f j p ∂μ) ≤ (if i = j then M else 0) + 1/2 := by
    by_cases e : i = j
    · subst j
      have h := integral_mono (μ := μ) ((fb i hi).mul (fb i hi)).int
        ((fb i hi).int.const_mul M) (fun p =>
          mul_le_mul_of_nonneg_right (cap i hi p) (f0 i hi p))
      rw [integral_const_mul, mass i hi, mul_one] at h
      rw [if_pos rfl]
      exact h.trans (le_add_of_nonneg_right (by norm_num : 0 ≤ (1:ℝ)/2))
    · have h := integral_mono (μ := μ) ((fb i hi).mul (fb j hj)).int
        (((fb i hi).int.inf (fb j hj).int).const_mul M) (fun p => by
          change f i p * f j p ≤ M * min (f i p) (f j p)
          rw [mul_min_of_nonneg _ _ Mpos.le]
          exact le_min (by
            rw [mul_comm (f i p)]
            exact mul_le_mul_of_nonneg_right (cap j hj p) (f0 i hi p))
            (mul_le_mul_of_nonneg_right (cap i hi p) (f0 j hj p)))
      rw [integral_const_mul] at h
      change _ ≤ M * ∫ p, min (f i p) (f j p) ∂μ at h
      refine h.trans (le_trans (mul_le_mul_of_nonneg_left (apart i hi j hj e) Mpos.le) ?_)
      rw [if_neg e, zero_add]
      exact le_of_eq (by field_simp [Mpos.ne'])
  have upper : (∫ p, F p * F p ∂μ) ≤ N*M + N^2/2 := by
    have expand (p) : F p * F p = ∑ i ∈ S, ∑ j ∈ S, f i p * f j p :=
      Finset.sum_mul_sum S S _ _
    simp_rw [expand]
    rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ fun j hj => ((fb i hi).mul (fb j hj)).int)]
    have linear (i) (hi : i ∈ S) :
        (∫ p, ∑ j ∈ S, f i p*f j p ∂μ) ≤ M + N*(1/2) := by
      rw [integral_finsetSum _ (fun j hj => ((fb i hi).mul (fb j hj)).int)]
      refine (Finset.sum_le_sum (fun j hj => term i j hi hj)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp [hi, N]
    exact (Finset.sum_le_sum linear).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; unfold N; ring)
  by_cases h : S.Nonempty
  · have npos : 0 < N := by
      change 0 < (S.card : ℝ)
      exact_mod_cast h.card_pos
    have le : N*N ≤ N*(2*M) := by nlinarith only [nz, upper]
    exact le_of_mul_le_mul_left le npos
  · have empty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [empty, Mpos.le]

/-- Insertion into a maximal separated family forces a common
descendant with one of the realized rows already in the family. -/
theorem bounded_density_forced_match {I : Type*} (A : Set I) (f : I → X → ℝ)
    {M : ℝ} (Mone : 1 ≤ M)
    (fb : ∀ i ∈ A, BM (f i))
    (f0 : ∀ i ∈ A, ∀ p, 0 ≤ f i p) (cap : ∀ i ∈ A, ∀ p, f i p ≤ M)
    (mass : ∀ i ∈ A, (∫ p, f i p ∂μ) = 1) :
    ∃ S : Finset I, (↑S : Set I) ⊆ A ∧ (S.card : ℝ) ≤ 2*M ∧
      ∀ i ∈ A, ∃ j ∈ S, 1 / (2*M) ≤ ∫ p, min (f i p) (f j p) ∂μ := by
  classical
  have Mpos : 0 < M := zero_lt_one.trans_le Mone
  let free (S : Finset I) : Prop := (↑S : Set I) ⊆ A ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (∫ p, min (f i p) (f j p) ∂μ) < 1/(2*M)
  have bound (S : Finset I) (h : free S) : (S.card : ℝ) ≤ 2*M :=
    separated_density_family_card S f Mpos (fun i hi => fb i (h.1 hi))
      (fun i hi => f0 i (h.1 hi)) (fun i hi => cap i (h.1 hi))
      (fun i hi => mass i (h.1 hi)) (fun i hi j hj ne => (h.2 i hi j hj ne).le)
  obtain ⟨K, hK⟩ := exists_nat_gt (2*M)
  let P (k : ℕ) := ∃ S : Finset I, free S ∧ S.card = k
  have zero : P 0 := ⟨∅, by simp [free], rfl⟩
  obtain ⟨S, hS, hs⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le K) zero
  refine ⟨S, hS.1, bound S hS, ?_⟩
  intro i hi
  have self : 1/(2*M) ≤ ∫ p, min (f i p) (f i p) ∂μ := by
    simp_rw [min_self]
    rw [mass i hi]
    apply (div_le_one (by positivity)).2
    linarith only [Mone]
  by_cases mem : i ∈ S
  · exact ⟨i, mem, self⟩
  by_contra! avoids
  have more : free (insert i S) := by
    refine ⟨fun j hj => ?_, fun j hj k hk ne => ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | h
      · exact hi
      · exact hS.1 h
    · rcases Finset.mem_insert.mp hj with eqj | hj'
      · subst j
        rcases Finset.mem_insert.mp hk with eqk | hk'
        · exact (ne eqk.symm).elim
        · exact avoids k hk'
      · rcases Finset.mem_insert.mp hk with eqk | hk'
        · subst k
          simpa only [min_comm] using avoids j hj'
        · exact hS.2 j hj' k hk' ne
  have more_bound := bound _ more
  have leK : (insert i S).card ≤ K := by exact_mod_cast more_bound.trans hK.le
  have larger := Nat.le_findGreatest leK (show P (insert i S).card from ⟨_, more, rfl⟩)
  rw [Finset.card_insert_of_notMem mem, hs] at larger
  omega


/-- The vacuum gives the reference probability for measuring retained
branches. It is independent of the chart used to describe a branch. -/
def wilsonVacuumLaw (μ : Measure X) (h : X → ℝ) : Measure X :=
  μ.withDensity (fun p => ENNReal.ofReal (h p ^ 2 / ∫ z, h z ^ 2 ∂μ))

theorem Ground.wilson_vacuum_probability {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) :
    IsProbabilityMeasure (wilsonVacuumLaw μ h) := by
  let Z := ∫ z, h z ^ 2 ∂μ
  have zp : 0 < Z := G.sq_int_pos
  constructor
  unfold wilsonVacuumLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (G.sq_bm.int.div_const Z) (Eventually.of_forall (fun p => div_nonneg (sq_nonneg _) zp.le)),
    integral_div]
  change ENNReal.ofReal (Z/Z) = 1
  rw [div_self zp.ne', ENNReal.ofReal_one]

theorem Ground.wilson_vacuum_integral {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    {f : X → ℝ} (_hf : BM f) :
    (∫ p, f p ∂wilsonVacuumLaw μ h) = vac μ h f := by
  let Z := ∫ z, h z ^ 2 ∂μ
  have zp : 0 < Z := G.sq_int_pos
  unfold wilsonVacuumLaw vac
  rw [integral_withDensity_eq_integral_toReal_smul
    (G.sq_bm.1.div_const Z).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun p => by
    change (ENNReal.ofReal (h p ^ 2 / Z)).toReal • f p = h p^2 * f p / Z
    rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) zp.le), smul_eq_mul]
    ring

/-- The forward transport of a vacuum-weighted branch, expressed
again in vacuum coordinates. This is the physical re-cut map. -/
theorem Ground.vacuum_density_recut (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (m : ℕ) (f : X → ℝ) (z : X) :
    advanceWilsonDensity μ k h (fun p => h p^2 * f p) m z =
      h z^2 * ratio μ (kpow μ k m) h f z := by
  have B := G.kpow_ground hk m
  have rev := hk.kpow_reversible (μ := μ) symm m
  unfold advanceWilsonDensity
  rw [← integral_rowDensity_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change (h p^2 * f p) * rowDensity μ (kpow μ k m) h p z =
    h z^2 * (rowDensity μ (kpow μ k m) h z p * f p)
  unfold rowDensity
  rw [B.eigen p, B.eigen z, rev p z]
  field_simp [B.lam_pos.ne', (G.weight.pos p).ne', (G.weight.pos z).ne']

/-- Transport an actual sublaw of mass `t` expressed relative to the
vacuum, without dropping the mass when passing to vacuum coordinates. -/
theorem Ground.advance_scaled_vacuum_branch (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (t : ℝ) (m : ℕ) {f : X → ℝ} (fb : BM f) (z : X) :
    let c := t / (∫ p, h p^2 ∂μ)
    advanceWilsonDensity μ k h (fun p => c * h p^2 * f p) m z =
      c * h z^2 * ((ratio μ k h)^[m+1]) f z := by
  intro c
  have pull : advanceWilsonDensity μ k h (fun p => c * h p^2 * f p) m z =
      c * advanceWilsonDensity μ k h (fun p => h p^2 * f p) m z := by
    unfold advanceWilsonDensity
    rw [← integral_const_mul]
    congr 1
    funext p
    ring
  rw [pull,G.vacuum_density_recut hk symm,G.kpow_ratio_eq_iterate hk fb,mul_assoc]

/-- Stationary branches that retain at least eta of the vacuum
admit a finite maximal family after every native continuation.
The bound uses the retained mass alone. Each branch in the
admissible collection matches one of the realized representatives. -/
theorem Ground.stationary_recut_forced_match (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (m : ℕ)
    {I : Type*} (A : Set I) (f : I → X → ℝ) {η : ℝ} (η0 : 0 < η) (η1 : η ≤ 1)
    (fb : ∀ i ∈ A, BM (f i))
    (f0 : ∀ i ∈ A, ∀ p, 0 ≤ f i p) (f1 : ∀ i ∈ A, ∀ p, f i p ≤ 1)
    (retained : ∀ i ∈ A, η ≤ vac μ h (f i)) :
    let g := fun i => fun p => ratio μ (kpow μ k m) h (f i) p / vac μ h (f i)
    ∃ S : Finset I, (↑S : Set I) ⊆ A ∧ (S.card : ℝ) ≤ 2/η ∧
      ∀ i ∈ A, ∃ j ∈ S, η/2 ≤ vac μ h (fun p => min (g i p) (g j p)) := by
  intro g
  let ν := wilsonVacuumLaw μ h
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let K := kpow μ k m
  let B := hk.kpow_bounds (μ := μ) m
  have GK := G.kpow_ground hk m
  have rev := hk.kpow_reversible (μ := μ) symm m
  have pos (i) (hi : i ∈ A) : 0 < vac μ h (f i) := η0.trans_le (retained i hi)
  have rb (i) (hi : i ∈ A) : BM (ratio μ K h (f i)) := B.ratio_bm G.weight (fb i hi)
  have gb (i) (hi : i ∈ A) : BM (g i) := by
    simpa only [g, div_eq_mul_inv] using (rb i hi).mul (BM.const (vac μ h (f i))⁻¹)
  have unit (i) (hi : i ∈ A) (p) :
      0 ≤ ratio μ K h (f i) p ∧ ratio μ K h (f i) p ≤ 1 := by
    rw [← integral_rowDensity_mul]
    have row := B.rowDensity_bm (μ := μ) G.bm p
    have row0 (z) := B.rowDensity_nonneg (μ := μ) G.weight p z
    refine ⟨integral_nonneg fun z => mul_nonneg (row0 z) (f0 i hi z), ?_⟩
    refine (integral_mono ((row.mul (fb i hi)).int) row.int (fun z => ?_)).trans_eq
      (B.rowDensity_one G.weight p)
    exact mul_le_of_le_one_right (row0 z) (f1 i hi z)
  have g0 (i) (hi : i ∈ A) (p) : 0 ≤ g i p :=
    div_nonneg (unit i hi p).1 (pos i hi).le
  have gcap (i) (hi : i ∈ A) (p) : g i p ≤ 1/η :=
    (div_le_div_of_nonneg_right (unit i hi p).2 (pos i hi).le).trans
      (div_le_div_of_nonneg_left zero_le_one η0 (retained i hi))
  have mean (i) (hi : i ∈ A) : (∫ p, g i p ∂ν) = 1 := by
    rw [G.wilson_vacuum_integral (gb i hi)]
    unfold vac g
    simp_rw [← mul_div_assoc]
    rw [integral_div, GK.stationary B rev (fb i hi)]
    field_simp [(G.sq_int_pos (μ := μ)).ne', (pos i hi).ne']
    unfold vac
    field_simp [(G.sq_int_pos (μ := μ)).ne']
  have bound : (1 : ℝ) ≤ 1/η := (le_div_iff₀ η0).2 (by simpa using η1)
  obtain ⟨S, sub, hs, cover⟩ := bounded_density_forced_match (μ := ν) A g bound gb g0 gcap mean
  refine ⟨S, sub, hs.trans_eq (by ring), fun i hi => ?_⟩
  obtain ⟨j, hj, hh⟩ := cover i hi
  have hjA := sub hj
  have minBM : BM (fun p => min (g i p) (g j p)) := by
    refine ⟨(gb i hi).1.min (gb j hjA).1, 1/η, fun p => ?_⟩
    rw [abs_of_nonneg (le_min (g0 i hi p) (g0 j hjA p))]
    exact (min_le_left _ _).trans (gcap i hi p)
  rw [G.wilson_vacuum_integral minBM] at hh
  have eq : 1 / (2 * (1 / η)) = η/2 := by field_simp
  exact ⟨j, hj, eq.symm.le.trans hh⟩


/-- The maximal separated family is stable under taking a new cut.
A proposed branch can be inserted at any cut. Since each genuine
continuation stays admissible, insertion either increases the
family or produces a common descendant with an existing row. -/
theorem bounded_density_forced_match_at_recut
    (A : Set (X → ℝ)) (P : (X → ℝ) → X → ℝ)
    (closed : ∀ f ∈ A, P f ∈ A) {M : ℝ} (Mone : 1 ≤ M)
    (fb : ∀ f ∈ A, BM f) (f0 : ∀ f ∈ A, ∀ p, 0 ≤ f p)
    (cap : ∀ f ∈ A, ∀ p, f p ≤ M) (mass : ∀ f ∈ A, (∫ p, f p ∂μ) = 1) :
    ∃ S : Finset (X → ℝ), (↑S : Set (X → ℝ)) ⊆ A ∧ (S.card : ℝ) ≤ 2*M ∧
      ∀ m u, u ∈ A → ∃ f ∈ S, ∃ d : ℕ,
        1/(2*M) ≤ ∫ p, min ((P^[d]) u p) ((P^[m+d]) f p) ∂μ := by
  classical
  have Mpos : 0 < M := zero_lt_one.trans_le Mone
  let q : ℝ := 1/(2*M)
  let ov := fun f g : X → ℝ => ∫ p, min (f p) (g p) ∂μ
  let free (S : Finset (X → ℝ)) : Prop := (↑S : Set (X → ℝ)) ⊆ A ∧
    ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∀ d : ℕ, ov ((P^[d]) f) ((P^[d]) g) < q
  have sub (d : ℕ) : ∀ f ∈ A, (P^[d]) f ∈ A := by
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
      intro f hf
      rw [Function.iterate_succ_apply']
      exact closed _ (ih f hf)
  have self (f) (hf : f ∈ A) : q ≤ ov f f := by
    unfold q ov
    simp_rw [min_self]
    rw [mass f hf]
    exact (div_le_one (by positivity)).2 (by linarith only [Mone])
  have bound (S : Finset (X → ℝ)) (h : free S) : (S.card : ℝ) ≤ 2*M :=
    separated_density_family_card S id Mpos (fun f hf => fb f (h.1 hf))
      (fun f hf => f0 f (h.1 hf)) (fun f hf => cap f (h.1 hf))
      (fun f hf => mass f (h.1 hf))
      (fun f hf g hg ne => (h.2 f hf g hg ne 0).le)
  obtain ⟨K, hK⟩ := exists_nat_gt (2*M)
  let Q (k : ℕ) := ∃ S : Finset (X → ℝ), free S ∧ S.card = k
  have zero : Q 0 := ⟨∅, by simp [free], rfl⟩
  obtain ⟨S, hS, hs⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le K) zero
  refine ⟨S, hS.1, bound S hS, fun m u hu => ?_⟩
  let T := S.image (P^[m])
  have inj : Set.InjOn (P^[m]) ↑S := by
    intro f hf g hg same
    by_contra ne
    have apart := hS.2 f hf g hg ne m
    rw [same] at apart
    exact (not_lt_of_ge (self _ (sub m g (hS.1 hg)))) apart
  have card : T.card = S.card := Finset.card_image_of_injOn inj
  have hT : free T := by
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
      exact sub m f₀ (hS.1 hf₀)
    · intro f hf g hg ne d
      obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g₀,hg₀,rfl⟩ := Finset.mem_image.mp hg
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hS.2 f₀ hf₀ g₀ hg₀ (fun e => ne (congrArg (P^[m]) e)) (d+m)
  by_cases mem : u ∈ T
  · obtain ⟨f,hf,same⟩ := Finset.mem_image.mp mem
    exact ⟨f,hf,0,by simpa only [Function.iterate_zero_apply, Nat.add_zero, same] using self u hu⟩
  by_contra! avoids
  have n (f : X → ℝ) (hf : f ∈ T) (d : ℕ) : ov ((P^[d]) u) ((P^[d]) f) < q := by
    obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
    rw [← Function.iterate_add_apply, Nat.add_comm d m]
    exact avoids f₀ hf₀ d
  have more : free (insert u T) := by
    refine ⟨fun f hf => ?_, fun f hf g hg ne d => ?_⟩
    · rcases Finset.mem_insert.mp hf with rfl | h
      · exact hu
      · exact hT.1 h
    · rcases Finset.mem_insert.mp hf with eqf | hf'
      · subst f
        rcases Finset.mem_insert.mp hg with eqg | hg'
        · exact (ne eqg.symm).elim
        · exact n g hg' d
      · rcases Finset.mem_insert.mp hg with eqg | hg'
        · subst g
          simpa only [ov, min_comm] using n f hf' d
        · exact hT.2 f hf' g hg' ne d
  have leK : (insert u T).card ≤ K := by exact_mod_cast (bound _ more).trans hK.le
  have larger := Nat.le_findGreatest leK (show Q (insert u T).card from ⟨_, more, rfl⟩)
  rw [Finset.card_insert_of_notMem mem, card, hs] at larger
  omega



/-- Finite-horizon maximality at a re-cut. The packing size can drop
at most once per family member, so one of the first K+1 consecutive
windows of width m has equal endpoint sizes. At that window the
translated maximal family is still maximal. -/
theorem bounded_density_forced_match_within_recut
    (A : Set (X → ℝ)) (P : (X → ℝ) → X → ℝ)
    (closed : ∀ f ∈ A, P f ∈ A) {M : ℝ} (Mone : 1 ≤ M)
    (fb : ∀ f ∈ A, BM f) (f0 : ∀ f ∈ A, ∀ p, 0 ≤ f p)
    (cap : ∀ f ∈ A, ∀ p, f p ≤ M) (mass : ∀ f ∈ A, (∫ p, f p ∂μ) = 1)
    (K : ℕ) (packing : 2*M ≤ (K : ℝ)) (m : ℕ) :
    ∃ S : Finset (X → ℝ), (↑S : Set (X → ℝ)) ⊆ A ∧ (S.card : ℝ) ≤ 2*M ∧
      ∀ s ≤ m, ∀ u ∈ A, ∃ f ∈ S, ∃ d ≤ K*m,
        1/(2*M) ≤ ∫ p, min ((P^[d]) u p) ((P^[s+d]) f p) ∂μ := by
  classical
  have Mpos : 0 < M := zero_lt_one.trans_le Mone
  let q : ℝ := 1/(2*M)
  let ov := fun f g : X → ℝ => ∫ p, min (f p) (g p) ∂μ
  let free (H : ℕ) (S : Finset (X → ℝ)) : Prop := (↑S : Set (X → ℝ)) ⊆ A ∧
    ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ∀ d ≤ H, ov ((P^[d]) f) ((P^[d]) g) < q
  have sub (d : ℕ) : ∀ f ∈ A, (P^[d]) f ∈ A := by
    induction d with
    | zero => exact fun _ h => h
    | succ d ih =>
      intro f hf
      rw [Function.iterate_succ_apply']
      exact closed _ (ih f hf)
  have self (f) (hf : f ∈ A) : q ≤ ov f f := by
    unfold q ov
    simp_rw [min_self]
    rw [mass f hf]
    exact (div_le_one (by positivity)).2 (by linarith only [Mone])
  have bound (H : ℕ) (S : Finset (X → ℝ)) (h : free H S) : (S.card : ℝ) ≤ 2*M :=
    separated_density_family_card S id Mpos (fun f hf => fb f (h.1 hf))
      (fun f hf => f0 f (h.1 hf)) (fun f hf => cap f (h.1 hf))
      (fun f hf => mass f (h.1 hf))
      (fun f hf g hg ne => (h.2 f hf g hg ne 0 (Nat.zero_le _)).le)
  have boundK (H : ℕ) (S : Finset (X → ℝ)) (h : free H S) : S.card ≤ K :=
    by exact_mod_cast (bound H S h).trans packing
  let Q (H t : ℕ) : Prop := ∃ S : Finset (X → ℝ), free H S ∧ S.card = t
  let N (H : ℕ) := Nat.findGreatest (Q H) K
  have spec (H : ℕ) : Q H (N H) :=
    Nat.findGreatest_spec (Nat.zero_le K) (show Q H 0 from ⟨∅,by simp [free],rfl⟩)
  have anti : Antitone N := by
    intro H₁ H₂ le
    obtain ⟨S,hS,eq⟩ := spec H₂
    have h' : free H₁ S := ⟨hS.1,fun f hf g hg ne d hd => hS.2 f hf g hg ne d (hd.trans le)⟩
    rw [← eq]
    exact Nat.le_findGreatest (boundK H₁ S h') (show Q H₁ S.card from ⟨S,h',rfl⟩)
  have same : ∃ k ≤ K, N (k*m) = N ((k+1)*m) := by
    by_contra! h
    have drops (k : ℕ) (hk : k ≤ K) : N ((k+1)*m) < N (k*m) :=
      lt_of_le_of_ne (anti (Nat.mul_le_mul_right m (Nat.le_succ k))) (Ne.symm (h k hk))
    have step (k : ℕ) (hk : k ≤ K+1) : N (k*m)+k ≤ K := by
      induction k with
      | zero => simpa only [zero_mul,add_zero,N] using (Nat.findGreatest_le (P := Q 0) (n := K))
      | succ k ih =>
        have t := ih (by omega)
        have s := drops k (by omega)
        omega
    have := step (K+1) le_rfl
    omega
  obtain ⟨k,hk,plateau⟩ := same
  let H := k*m
  have step : (k+1)*m = H+m := by simp [H,Nat.succ_mul]
  obtain ⟨S,hS,hcard⟩ := spec (H+m)
  have maxim : S.card = N H := hcard.trans (by rw [← step]; exact plateau.symm)
  refine ⟨S,hS.1,bound _ S hS,?_⟩
  intro s hm u hu
  let T := S.image (P^[s])
  have inj : Set.InjOn (P^[s]) ↑S := by
    intro f hf g hg eq
    by_contra ne
    have apart := hS.2 f hf g hg ne s (by omega)
    rw [eq] at apart
    exact (not_lt_of_ge (self _ (sub s g (hS.1 hg)))) apart
  have card : T.card = S.card := Finset.card_image_of_injOn inj
  have hT : free H T := by
    refine ⟨?_,?_⟩
    · intro f hf
      obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
      exact sub s f₀ (hS.1 hf₀)
    · intro f hf g hg ne d hd
      obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨g₀,hg₀,rfl⟩ := Finset.mem_image.mp hg
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      exact hS.2 f₀ hf₀ g₀ hg₀ (fun e => ne (congrArg (P^[s]) e)) (d+s) (by omega)
  have horizon : H ≤ K*m := Nat.mul_le_mul_right m hk
  by_cases mem : u ∈ T
  · obtain ⟨f,hf,e⟩ := Finset.mem_image.mp mem
    exact ⟨f,hf,0,Nat.zero_le _,by simpa only [Function.iterate_zero_apply,Nat.add_zero,e] using self u hu⟩
  by_contra! avoids
  have n (f : X → ℝ) (hf : f ∈ T) (d : ℕ) (hd : d ≤ H) :
      ov ((P^[d]) u) ((P^[d]) f) < q := by
    obtain ⟨f₀,hf₀,rfl⟩ := Finset.mem_image.mp hf
    rw [← Function.iterate_add_apply,Nat.add_comm d s]
    exact avoids f₀ hf₀ d (hd.trans horizon)
  have more : free H (insert u T) := by
    refine ⟨fun f hf => ?_,fun f hf g hg ne d hd => ?_⟩
    · rcases Finset.mem_insert.mp hf with rfl|h
      · exact hu
      · exact hT.1 h
    · rcases Finset.mem_insert.mp hf with rfl|hf'
      · rcases Finset.mem_insert.mp hg with e|hg'
        · exact (ne e.symm).elim
        · exact n g hg' d hd
      · rcases Finset.mem_insert.mp hg with rfl|hg'
        · simpa only [ov,min_comm] using n f hf' d hd
        · exact hT.2 f hf' g hg' ne d hd
  have larger := Nat.le_findGreatest (boundK H _ more)
    (show Q H (insert u T).card from ⟨_,more,rfl⟩)
  change (insert u T).card ≤ N H at larger
  rw [Finset.card_insert_of_notMem mem,card,maxim] at larger
  omega

/-- Admissible stationary branches are normalized densities on the
vacuum with a common mass envelope. -/
def IsWilsonVacuumBranch (μ : Measure X) (h : X → ℝ) (M : ℝ) (f : X → ℝ) : Prop :=
  BM f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ M) ∧ vac μ h f = 1

omit [IsProbabilityMeasure μ] in
/-- A retained part of the stationary law is one of the actual
candidates for insertion after normalization. -/
theorem vacuum_branch_of_retained_weight {η : ℝ} {h u : X → ℝ}
    (η0 : 0 < η) (hu : BM u)
    (u0 : ∀ x, 0 ≤ u x) (u1 : ∀ x, u x ≤ 1) (retained : η ≤ vac μ h u) :
    IsWilsonVacuumBranch μ h (1/η) (fun x => u x / vac μ h u) := by
  let t := vac μ h u
  have tpos : 0 < t := η0.trans_le retained
  refine ⟨by simpa only [div_eq_mul_inv] using hu.mul (BM.const t⁻¹), ?_, ?_⟩
  · intro x
    exact ⟨div_nonneg (u0 x) tpos.le,
      (div_le_div_of_nonneg_right (u1 x) tpos.le).trans
        (div_le_div_of_nonneg_left zero_le_one η0 retained)⟩
  · change (∫ x, h x ^ 2 * (u x / t) ∂μ) / (∫ z, h z ^ 2 ∂μ) = 1
    simp_rw [← mul_div_assoc]
    rw [integral_div, div_right_comm]
    change t/t = 1
    exact div_self tpos.ne'

/-- Maximal-family insertion holds after any number of native cuts
for the stationary branch carrier. Neither the family size nor the
matching threshold uses the lattice-dependent kernel lower bound. -/
theorem Ground.vacuum_branch_forced_match_at_recut (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (symm : ∀ x y, k x y = k y x) {M : ℝ} (Mone : 1 ≤ M) :
    let P := ratio μ k h
    let A : Set (X → ℝ) := IsWilsonVacuumBranch μ h M
    ∃ S : Finset (X → ℝ), (↑S : Set (X → ℝ)) ⊆ A ∧ (S.card : ℝ) ≤ 2*M ∧
      ∀ m u, u ∈ A → ∃ f ∈ S, ∃ d : ℕ,
        1/(2*M) ≤ vac μ h (fun p => min ((P^[d]) u p) ((P^[m+d]) f p)) := by
  intro P A
  let ν := wilsonVacuumLaw μ h
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  have fb (f) (hf : f ∈ A) : BM f := hf.1
  have f0 (f) (hf : f ∈ A) (p) : 0 ≤ f p := (hf.2.1 p).1
  have fM (f) (hf : f ∈ A) (p) : f p ≤ M := (hf.2.1 p).2
  have mass (f) (hf : f ∈ A) : (∫ p, f p ∂ν) = 1 :=
    (G.wilson_vacuum_integral (fb f hf)).trans hf.2.2
  have closed (f) (hf : f ∈ A) : P f ∈ A := by
    refine ⟨hk.ratio_bm G.weight (fb f hf), ?_, ?_⟩
    · intro x
      exact hk.ratio_stays G.weight (fb f hf) (c := 0) (D := M)
        (f0 f hf) (fun p => by simpa only [zero_add] using fM f hf p) x |>.imp_right
        (fun hle => by simpa only [zero_add] using hle)
    · change vac μ h (ratio μ k h f) = 1
      unfold vac
      rw [G.stationary hk symm (fb f hf)]
      exact hf.2.2
  obtain ⟨S, hS, card, cover⟩ := bounded_density_forced_match_at_recut
    (μ := ν) A P closed Mone fb f0 fM mass
  refine ⟨S, hS, card, fun m u hu => ?_⟩
  obtain ⟨f, hf, d, paid⟩ := cover m u hu
  have bp (n : ℕ) (v : X → ℝ) (hb : BM v) : BM ((P^[n]) v) := by
    induction n with
    | zero => exact hb
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm G.weight ih
  let r := (P^[d]) u
  let s := (P^[m+d]) f
  have hr : BM r := bp d u (fb u hu)
  have hs : BM s := bp (m+d) f (fb f (hS hf))
  have common : BM (fun p => min (r p) (s p)) := by
    obtain ⟨U, hU⟩ := hr.2
    obtain ⟨V, hV⟩ := hs.2
    refine ⟨hr.1.min hs.1, max U V, fun p => ?_⟩
    change |min (r p) (s p)| ≤ max U V
    rcases le_total (r p) (s p) with le | le
    · rw [min_eq_left le]; exact (hU p).trans (le_max_left ..)
    · rw [min_eq_right le]; exact (hV p).trans (le_max_right ..)
  exact ⟨f, hf, d, paid.trans_eq (G.wilson_vacuum_integral common)⟩



/-- Vacuum-normalized Wilson branches obey the finite-horizon
maximal-family estimate with no kernel minorization in the deadline. -/
theorem Ground.vacuum_branch_bounded_match_at_recut (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (symm : ∀ x y, k x y = k y x) {M : ℝ} (Mone : 1 ≤ M)
    (K : ℕ) (packing : 2*M ≤ (K : ℝ)) (m : ℕ) :
    let P := ratio μ k h
    let A : Set (X → ℝ) := IsWilsonVacuumBranch μ h M
    ∃ S : Finset (X → ℝ), (↑S : Set (X → ℝ)) ⊆ A ∧ (S.card : ℝ) ≤ 2*M ∧
      ∀ s ≤ m, ∀ u ∈ A, ∃ f ∈ S, ∃ d ≤ K*m,
        1/(2*M) ≤ vac μ h (fun p => min ((P^[d]) u p) ((P^[s+d]) f p)) := by
  intro P A
  let ν := wilsonVacuumLaw μ h
  let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  have fb (f) (hf : f ∈ A) : BM f := hf.1
  have f0 (f) (hf : f ∈ A) (p) : 0 ≤ f p := (hf.2.1 p).1
  have fM (f) (hf : f ∈ A) (p) : f p ≤ M := (hf.2.1 p).2
  have mass (f) (hf : f ∈ A) : (∫ p, f p ∂ν) = 1 :=
    (G.wilson_vacuum_integral (fb f hf)).trans hf.2.2
  have closed (f) (hf : f ∈ A) : P f ∈ A := by
    refine ⟨hk.ratio_bm G.weight (fb f hf), ?_, ?_⟩
    · intro x
      exact hk.ratio_stays G.weight (fb f hf) (c := 0) (D := M)
        (f0 f hf) (fun p => by simpa only [zero_add] using fM f hf p) x |>.imp_right
        (fun hle => by simpa only [zero_add] using hle)
    · change vac μ h (ratio μ k h f) = 1
      unfold vac
      rw [G.stationary hk symm (fb f hf)]
      exact hf.2.2
  obtain ⟨S,hS,card,cover⟩ := bounded_density_forced_match_within_recut
    (μ := ν) A P closed Mone fb f0 fM mass K packing m
  refine ⟨S,hS,card,?_⟩
  intro s hs u hu
  obtain ⟨f,hf,d,hd,paid⟩ := cover s hs u hu
  have bp (n : ℕ) (v : X → ℝ) (hv : BM v) : BM ((P^[n]) v) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm G.weight ih
  let r := (P^[d]) u
  let s' := (P^[s+d]) f
  have hr : BM r := bp d u (fb u hu)
  have hs' : BM s' := bp (s+d) f (fb f (hS hf))
  have common : BM (fun p => min (r p) (s' p)) := by
    obtain ⟨U,hU⟩ := hr.2
    obtain ⟨V,hV⟩ := hs'.2
    refine ⟨hr.1.min hs'.1,max U V,?_⟩
    intro p
    change |min (r p) (s' p)| ≤ max U V
    rcases le_total (r p) (s' p) with le|le
    · rw [min_eq_left le]; exact (hU p).trans (le_max_left ..)
    · rw [min_eq_right le]; exact (hV p).trans (le_max_right ..)
  exact ⟨f,hf,d,hd,paid.trans_eq (G.wilson_vacuum_integral common)⟩

/-- The two pinned residual laws at an intermediate cut, averaged
against the actual independent stationary parent law. The selector
is applied before any downstream child is sampled. -/
def averagedPinnedRemainder (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (j : ℕ) (w : X × X → ℝ) (z : X) : ℝ :=
  let ν := wilsonVacuumLaw μ h
  ∫ p, w p * rowRemainder μ (kpow μ k j) h p.1 p.2 z ∂ν.prod ν

/-- Write a retained pinned branch in normalized vacuum coordinates. -/
def averagedPinnedSelector (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (j : ℕ) (w : X × X → ℝ) (z : X) : ℝ :=
  averagedPinnedRemainder μ k h j w z / (h z^2 / ∫ x, h x^2 ∂μ)

private theorem Ground.averaged_pinned_joint_bm (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j : ℕ)
    {w : X × X → ℝ} (wb : BM w) :
    BM (fun v : (X × X) × X =>
      w v.1 * rowRemainder μ (kpow μ k j) h v.1.1 v.1.2 v.2) := by
  let K := kpow μ k j
  let T := rowDensity μ K h
  let B := hk.kpow_bounds (μ := μ) j
  have GK := G.kpow_ground hk j
  have tb := hk.blockDensity_joint G j
  have pos (x z) : 0 ≤ T x z := B.rowDensity_nonneg (μ := μ) GK.weight x z
  have aBM : BM (fun v : (X × X) × X => T v.1.1 v.2) :=
    Replica.bm_comp tb (measurable_fst.fst.prodMk measurable_snd)
  have bBM : BM (fun v : (X × X) × X => T v.1.2 v.2) :=
    Replica.bm_comp tb (measurable_fst.snd.prodMk measurable_snd)
  have mb : BM (fun v : (X × X) × X => min (T v.1.1 v.2) (T v.1.2 v.2)) := by
    obtain ⟨C,hC⟩ := aBM.2
    refine ⟨aBM.1.min bBM.1, C, fun v => ?_⟩
    change |min (T v.1.1 v.2) (T v.1.2 v.2)| ≤ C
    rw [abs_of_nonneg (le_min (pos _ _) (pos _ _))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC v))
  exact (Replica.bm_comp wb measurable_fst).mul (aBM.sub mb)

/-- Re-cut the actual pinned residual law while retaining its
stationary parent weight. Its output is a submeasure of the same
vacuum law, so no lower bound on a pinned row or chart volume is
needed to obtain a valid stationary selector. -/
theorem Ground.averaged_pinned_selector (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (symm : ∀ x y, k x y = k y x) (j : ℕ)
    {w : X × X → ℝ} (wb : BM w) (w0 : ∀ p, 0 ≤ w p) (w1 : ∀ p, w p ≤ 1) :
    BM (averagedPinnedSelector μ k h j w) ∧
      ∀ z, 0 ≤ averagedPinnedSelector μ k h j w z ∧ averagedPinnedSelector μ k h j w z ≤ 1 := by
  let ν := wilsonVacuumLaw μ h
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let K := kpow μ k j
  let T := rowDensity μ K h
  let R := averagedPinnedRemainder μ k h j w
  let Z := ∫ x, h x^2 ∂μ
  let d := fun x => h x^2 / Z
  have z0 : 0 < Z := G.sq_int_pos
  have d0 (x) : 0 < d x := div_pos (sq_pos_of_pos (G.weight.pos x)) z0
  have B := hk.kpow_bounds (μ := μ) j
  have GK := G.kpow_ground hk j
  have pos (x z) : 0 ≤ T x z := B.rowDensity_nonneg (μ := μ) GK.weight x z
  have cBM (z) : BM (T · z) :=
    Replica.bm_comp (hk.blockDensity_joint G j) (measurable_id.prodMk measurable_const)
  have invariant (z) : (∫ p : X × X, T p.1 z ∂ν.prod ν) = d z := by
    have factor := integral_prod_mul (μ := ν) (ν := ν) (T · z) (fun _ : X => (1:ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at factor
    rw [factor, G.wilson_vacuum_integral (cBM z)]
    have H := G.vacuum_density_recut hk symm j (fun _ => 1) z
    rw [← integral_rowDensity_mul] at H
    simp only [mul_one] at H
    rw [B.rowDensity_one GK.weight z, mul_one] at H
    change (∫ p, h p^2 * T p z ∂μ) = h z^2 at H
    change (∫ p, h p^2 * T p z ∂μ) / Z = d z
    rw [H]
  let F := fun v : (X × X) × X => w v.1 * rowRemainder μ K h v.1.1 v.1.2 v.2
  have fBM : BM F := G.averaged_pinned_joint_bm hk j wb
  have weight (p : X × X) (z) : 0 ≤ F (p,z) ∧ F (p,z) ≤ T p.1 z := by
    have s0 : 0 ≤ rowRemainder μ K h p.1 p.2 z := sub_nonneg.mpr (min_le_left _ _)
    have le : rowRemainder μ K h p.1 p.2 z ≤ T p.1 z :=
      sub_le_self _ (le_min (pos _ _) (pos _ _))
    exact ⟨mul_nonneg (w0 p) s0, (mul_le_of_le_one_left s0 (w1 p)).trans le⟩
  have range (z) : 0 ≤ R z ∧ R z ≤ d z := by
    change 0 ≤ (∫ p, F (p,z) ∂ν.prod ν) ∧ (∫ p, F (p,z) ∂ν.prod ν) ≤ d z
    refine ⟨integral_nonneg fun p => (weight p z).1, ?_⟩
    rw [← invariant z]
    exact integral_mono (μ := ν.prod ν)
      (Replica.bm_comp fBM (measurable_id.prodMk measurable_const)).int
      (Replica.bm_comp (cBM z) measurable_fst).int (fun p => (weight p z).2)
  have rm : Measurable R := fBM.1.stronglyMeasurable.integral_prod_left'.measurable
  have sel (z) : 0 ≤ R z/d z ∧ R z/d z ≤ 1 :=
    ⟨div_nonneg (range z).1 (d0 z).le, (div_le_one (d0 z)).mpr (range z).2⟩
  refine ⟨⟨rm.div (G.sq_bm.1.div_const Z), 1, fun z => ?_⟩, sel⟩
  change |R z/d z| ≤ 1
  rw [abs_of_nonneg (sel z).1]
  exact (sel z).2


/-- The retained selector has exactly the unmatched mass of the
actual pinned rows, with their original source weight. -/
theorem Ground.averaged_pinned_selector_mass (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (j : ℕ) {w : X × X → ℝ} (wb : BM w) :
    let ν := wilsonVacuumLaw μ h
    vac μ h (averagedPinnedSelector μ k h j w) =
      ∫ p, w p * (1 - rowCommon μ (kpow μ k j) h p) ∂ν.prod ν := by
  intro ν
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let K := kpow μ k j
  let R := averagedPinnedRemainder μ k h j w
  let Z := ∫ x, h x^2 ∂μ
  have z0 : 0 < Z := G.sq_int_pos
  have eq (z) : h z^2 * averagedPinnedSelector μ k h j w z = Z * R z := by
    change h z^2 * (R z / (h z^2 / Z)) = Z * R z
    field_simp [(G.weight.pos z).ne', z0.ne']
  have norm : vac μ h (averagedPinnedSelector μ k h j w) = ∫ z, R z ∂μ := by
    unfold vac
    simp_rw [eq]
    rw [integral_const_mul]
    change Z * (∫ z, R z ∂μ) / Z = _
    exact mul_div_cancel_left₀ _ z0.ne'
  rw [norm]
  let F := fun (p : X × X) z => w p * rowRemainder μ K h p.1 p.2 z
  have iF : Integrable (Function.uncurry F) (ν.prod ν |>.prod μ) :=
    (G.averaged_pinned_joint_bm hk j wb).int
  change (∫ z, ∫ p, F p z ∂ν.prod ν ∂μ) = _
  rw [← integral_integral_swap (f := F) iF]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change (∫ z, w p * rowRemainder μ K h p.1 p.2 z ∂μ) =
    w p * (1 - rowCommon μ K h p)
  rw [integral_const_mul, (hk.kpow_bounds (μ := μ) j).row_remainder_mass
    (G.kpow_ground hk j).weight]

/-- The two averaged pinned branches carry opposite ancestry from the
same weighted parent pairs. Their difference gives the original
signed readout at the re-cut. -/
theorem Ground.averaged_pinned_selector_readout (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (j : ℕ) {w : X × X → ℝ} (wb : BM w)
    {f : X → ℝ} (hf : BM f) :
    let ν := wilsonVacuumLaw μ h
    let K := kpow μ k j
    let w' := fun p : X × X => w p.swap
    vac μ h (fun z => (averagedPinnedSelector μ k h j w z -
      averagedPinnedSelector μ k h j w' z) * f z) =
    ∫ p, w p * (ratio μ K h f p.1 - ratio μ K h f p.2) ∂ν.prod ν := by
  intro ν K w'
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let T := rowDensity μ K h
  let R := fun (p : X × X) z => rowRemainder μ K h p.1 p.2 z
  let Z := ∫ x, h x^2 ∂μ
  let V := fun w z => averagedPinnedRemainder μ k h j w z
  have z0 : 0 < Z := G.sq_int_pos
  have e (z) : h z^2 * ((averagedPinnedSelector μ k h j w z -
      averagedPinnedSelector μ k h j w' z) * f z) = Z * ((V w z - V w' z) * f z) := by
    change h z^2 * ((V w z / (h z^2 / Z) - V w' z / (h z^2 / Z)) * f z) =
      Z * ((V w z - V w' z) * f z)
    field_simp [(G.weight.pos z).ne', z0.ne']
  unfold vac
  simp_rw [e]
  rw [integral_const_mul]
  change (Z * (∫ z, (V w z - V w' z) * f z ∂μ)) / Z = _
  rw [mul_comm Z, mul_div_cancel_right₀ _ z0.ne']
  have ps : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  have wb' : BM w' := Replica.bm_comp wb ps.measurable
  have i := G.averaged_pinned_joint_bm hk j wb
  have i' := G.averaged_pinned_joint_bm hk j wb'
  let L := fun (p : X × X) z => w p * (T p.1 z - T p.2 z) * f z
  have tb := hk.blockDensity_joint G j
  have lb : BM (Function.uncurry L) :=
    ((Replica.bm_comp wb measurable_fst).mul
      ((Replica.bm_comp tb (measurable_fst.fst.prodMk measurable_snd)).sub
        (Replica.bm_comp tb (measurable_fst.snd.prodMk measurable_snd)))).mul
      (Replica.bm_comp hf measurable_snd)
  have point (z : X) :
      (V w z - V w' z) * f z = ∫ p, L p z ∂ν.prod ν := by
    have sw := ps.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun p => w' p * R p z)
    change (∫ p, w p * R p.swap z ∂ν.prod ν) = V w' z at sw
    have rb : BM (fun p => w p * R p z) :=
      Replica.bm_comp i (measurable_id.prodMk measurable_const)
    have rb' : BM (fun p => w p * R p.swap z) :=
      Replica.bm_comp (Replica.bm_comp i' (measurable_id.prodMk measurable_const)) ps.measurable
    rw [← sw]
    change ((∫ p, w p * R p z ∂ν.prod ν) - (∫ p, w p * R p.swap z ∂ν.prod ν))*f z = _
    rw [← integral_sub rb.int rb'.int, ← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    change (w p * R p z - w p * R p.swap z) * f z = L p z
    unfold L R rowRemainder
    dsimp only [Prod.swap, Prod.fst, Prod.snd]
    rw [min_comm (rowDensity μ K h p.2 z) (rowDensity μ K h p.1 z)]
    unfold T
    ring
  simp_rw [point]
  rw [← integral_integral_swap (f := L) (lb.int (μ := (ν.prod ν).prod μ))]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  let B := hk.kpow_bounds (μ := μ) j
  let GK := G.kpow_ground hk j
  unfold L
  simp only [mul_assoc]
  rw [integral_const_mul, ← integral_rowDensity_mul, ← integral_rowDensity_mul]
  congr 1
  simp only [sub_mul]
  exact integral_sub ((B.rowDensity_bm GK.bm p.1).mul hf).int
    ((B.rowDensity_bm GK.bm p.2).mul hf).int


/-- Opposite branches from the same weighted parents have equal
unmatched mass, including after stationary averaging. -/
theorem Ground.averaged_pinned_selector_same_mass (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j : ℕ) {w : X × X → ℝ} (wb : BM w) :
    vac μ h (averagedPinnedSelector μ k h j w) =
      vac μ h (averagedPinnedSelector μ k h j (fun p => w p.swap)) := by
  let ν := wilsonVacuumLaw μ h
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  have ps : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  let w' := fun p : X × X => w p.swap
  have wb' : BM w' := Replica.bm_comp wb ps.measurable
  rw [G.averaged_pinned_selector_mass hk j wb, G.averaged_pinned_selector_mass hk j wb']
  have e := ps.integral_comp' (f := MeasurableEquiv.prodComm)
    (fun p : X × X => w' p * (1 - rowCommon μ (kpow μ k j) h p))
  rw [← e]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change w p * (1 - rowCommon μ (kpow μ k j) h p) =
    w p * (1 - rowCommon μ (kpow μ k j) h p.swap)
  unfold rowCommon
  simp only [Prod.swap, min_comm (rowDensity μ (kpow μ k j) h p.2 _)]

/-- Extract the two candidates without assuming a mass floor. If the
unmatched mass is below eta the signed prediction is already small.
Otherwise both actual branches enter the maximal-family theorem
with the same retained mass. -/
theorem Ground.averaged_pinned_branch_dichotomy (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (symm : ∀ x y, k x y = k y x) (j : ℕ)
    {w : X × X → ℝ} (wb : BM w) (w0 : ∀ p, 0 ≤ w p) (w1 : ∀ p, w p ≤ 1)
    {η : ℝ} (η0 : 0 < η) :
    let ν := wilsonVacuumLaw μ h
    let K := kpow μ k j
    let a := averagedPinnedSelector μ k h j w
    let b := averagedPinnedSelector μ k h j (fun p => w p.swap)
    let t := vac μ h a
    ((∀ (f : X → ℝ) (F : ℝ), BM f → (∀ z, |f z| ≤ F) → 0 ≤ F →
      |∫ p, w p * (ratio μ K h f p.1 - ratio μ K h f p.2) ∂ν.prod ν| ≤ 2*F*η)) ∨
    (η ≤ t ∧ IsWilsonVacuumBranch μ h (1/η) (fun z => a z / t) ∧
      IsWilsonVacuumBranch μ h (1/η) (fun z => b z / t)) := by
  intro ν K a b t
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  have A := G.averaged_pinned_selector hk symm j wb w0 w1
  let w' := fun p : X × X => w p.swap
  have ps : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  have wb' : BM w' := Replica.bm_comp wb ps.measurable
  have B := G.averaged_pinned_selector hk symm j wb' (fun p => w0 p.swap) (fun p => w1 p.swap)
  have eq : vac μ h a = vac μ h b := G.averaged_pinned_selector_same_mass hk j wb
  by_cases ht : η ≤ t
  · refine Or.inr ⟨ht, vacuum_branch_of_retained_weight η0 A.1
      (fun z => (A.2 z).1) (fun z => (A.2 z).2) ht, ?_⟩
    change IsWilsonVacuumBranch μ h (1/η) (fun z => b z / vac μ h a)
    rw [eq]
    apply vacuum_branch_of_retained_weight η0 B.1 (fun z => (B.2 z).1) (fun z => (B.2 z).2)
    exact ht.trans_eq eq
  · refine Or.inl fun f F hf fcap F0 => ?_
    have read := G.averaged_pinned_selector_readout hk j wb hf
    change vac μ h (fun z => (a z-b z)*f z) = _ at read
    rw [← read, ← G.wilson_vacuum_integral ((A.1.sub B.1).mul hf)]
    refine abs_integral_le_integral_abs.trans ?_
    have P : BM (fun z => (a z-b z)*f z) := (A.1.sub B.1).mul hf
    have absI : Integrable (fun z => |(a z-b z)*f z|) ν := by
      simpa only [Real.norm_eq_abs] using (P.int (μ := ν)).norm
    have sumB : BM (fun z => a z+b z) := by
      refine ⟨A.1.1.add B.1.1, 2, fun z => ?_⟩
      change |a z+b z| ≤ 2
      rw [abs_of_nonneg (add_nonneg (A.2 z).1 (B.2 z).1)]
      linarith only [(A.2 z).2, (B.2 z).2]
    have le := integral_mono (μ := ν) absI (sumB.int.const_mul F) (fun z => by
      change |(a z-b z)*f z| ≤ F*(a z+b z)
      rw [abs_mul, mul_comm F]
      have ab := abs_sub (a z) (b z)
      rw [abs_of_nonneg (A.2 z).1, abs_of_nonneg (B.2 z).1] at ab
      exact mul_le_mul ab (fcap z) (abs_nonneg _) (add_nonneg (A.2 z).1 (B.2 z).1))
    rw [integral_const_mul, integral_add (A.1.int (μ := ν)) (B.1.int (μ := ν)),
      G.wilson_vacuum_integral A.1, G.wilson_vacuum_integral B.1, ← eq] at le
    refine le.trans ?_
    change F * (t+t) ≤ 2*F*η
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge ht) F0]


/-- The actual positive source weight for a bounded vacuum readout. -/
def pinnedReadoutWeight (g : X → ℝ) (D : ℝ) (p : X × X) : ℝ :=
  max 0 (g p.1 - g p.2) / D

/-- Vacuum covariance is exactly the difference of the two selectors
obtained from the pinned residual histories. -/
theorem Ground.averaged_pinned_selector_covariance (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (j : ℕ)
    {f g : X → ℝ} (hf : BM f) (hg : BM g) {D : ℝ} (D0 : 0 < D)
    (cap : ∀ x y, g x - g y ≤ D) :
    let K := kpow μ k j
    let f' := ratio μ K h f
    let w := pinnedReadoutWeight g D
    let a := averagedPinnedSelector μ k h j w
    let b := averagedPinnedSelector μ k h j (fun p => w p.swap)
    D * vac μ h (fun z => (a z - b z) * f z) =
      vac μ h (fun z => g z * f' z) - vac μ h g * vac μ h f' := by
  intro K f' w a b
  let ν := wilsonVacuumLaw μ h
  let : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  have ps : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  have qb := (Replica.bm_comp hg measurable_fst).sub (Replica.bm_comp hg measurable_snd)
  have wb : BM w := by
    refine ⟨(measurable_const.max qb.1).div_const D, 1, fun p => ?_⟩
    change |max 0 (g p.1 - g p.2) / D| ≤ 1
    rw [abs_of_nonneg (div_nonneg (le_max_left _ _) D0.le)]
    exact (div_le_one D0).2 (max_le D0.le (cap ..))
  have rf : BM f' := (hk.kpow_bounds (μ := μ) j).ratio_bm G.weight hf
  let u := fun p : X × X => f' p.1 - f' p.2
  let v := fun p : X × X => (g p.1 - g p.2) * u p
  have ub : BM u := (Replica.bm_comp rf measurable_fst).sub (Replica.bm_comp rf measurable_snd)
  let I := ∫ p, w p*u p ∂ν.prod ν
  have re := G.averaged_pinned_selector_readout hk j wb hf
  change vac μ h (fun z => (a z-b z)*f z) = I at re
  rw [re]
  have swap : (∫ p, w p.swap * u p ∂ν.prod ν) = -I := by
    have J := ps.integral_comp' (f := MeasurableEquiv.prodComm) (fun p => w p*u p)
    change (∫ p, w p.swap * (f' p.2 - f' p.1) ∂ν.prod ν) = I at J
    have J' : (∫ p, -(w p.swap*u p) ∂ν.prod ν) = I := by
      simpa only [u, ← mul_neg, neg_sub] using J
    rw [integral_neg] at J'
    linarith only [J']
  have algebra (p : X × X) : v p = D*(w p*u p - w p.swap*u p) := by
    unfold v w pinnedReadoutWeight
    dsimp only [Prod.swap, Prod.fst, Prod.snd]
    rcases le_total (g p.1) (g p.2) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_div]
      field_simp [D0.ne']
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), zero_div]
      field_simp [D0.ne']
      ring
  have I' : (∫ p, v p ∂ν.prod ν) = 2 * (D*I) := by
    simp_rw [algebra]
    rw [integral_const_mul, integral_sub (wb.mul ub).int
      ((Replica.bm_comp wb ps.measurable).mul ub).int, swap]
    change D * (I- -I) = 2*(D*I)
    ring
  have p1 : Integrable (fun p : X × X => g p.1 * f' p.1) (ν.prod ν) :=
    (Replica.bm_comp (hg.mul rf) measurable_fst).int
  have p2 : Integrable (fun p : X × X => g p.2 * f' p.2) (ν.prod ν) :=
    (Replica.bm_comp (hg.mul rf) measurable_snd).int
  have p3 : Integrable (fun p : X × X => g p.1 * f' p.2) (ν.prod ν) := hg.int.mul_prod rf.int
  have p4 : Integrable (fun p : X × X => f' p.1 * g p.2) (ν.prod ν) := rf.int.mul_prod hg.int
  have e (p : X × X) :
      v p = (g p.1*f' p.1 + g p.2*f' p.2) - (g p.1*f' p.2 + f' p.1*g p.2) := by
    unfold v u
    ring
  have j1 : (∫ p : X × X, g p.1 * f' p.1 ∂ν.prod ν) = ∫ z, g z * f' z ∂ν := by
    have j := integral_prod_mul (μ := ν) (ν := ν) (fun z => g z * f' z) (fun _ : X => (1:ℝ))
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using j
  have j2 : (∫ p : X × X, g p.2 * f' p.2 ∂ν.prod ν) = ∫ z, g z * f' z ∂ν := by
    have j := integral_prod_mul (μ := ν) (ν := ν) (fun _ : X => (1:ℝ)) (fun z => g z * f' z)
    simpa only [one_mul, integral_const, probReal_univ, one_smul] using j
  simp_rw [e] at I'
  rw [integral_sub (f := fun p : X × X => g p.1*f' p.1 + g p.2*f' p.2)
      (g := fun p : X × X => g p.1*f' p.2 + f' p.1*g p.2) (p1.add p2) (p3.add p4),
    integral_add p1 p2, integral_add p3 p4, j1, j2, integral_prod_mul g f', integral_prod_mul f' g,
    G.wilson_vacuum_integral (hg.mul rf), G.wilson_vacuum_integral hg,
    G.wilson_vacuum_integral rf] at I'
  nlinarith only [I']


/-- The part of a proposed member outside the actual opposite law. -/
def wilsonMemberExcess (candidate opposite : X → ℝ) (z : X) : ℝ :=
  candidate z - min (candidate z) (opposite z)

private theorem min_cut_budget {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min a (b+c) ≤ min a b + min a c := by
  rcases le_total a b with ab | ab <;> rcases le_total a c with ac | ac
  · rw [min_eq_left ab, min_eq_left ac]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_left ab, min_eq_right ac]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right ab, min_eq_left ac]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right ab, min_eq_right ac]
    exact min_le_right _ _

theorem Ground.advance_owned_density_mono (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ) {f g : X → ℝ} (hf : BM f) (hg : BM g)
    (fg : ∀ p, f p ≤ g p) (z : X) :
    advanceWilsonDensity μ k h f m z ≤ advanceWilsonDensity μ k h g m z := by
  let K := rowDensity μ (kpow μ k m) h
  have col : BM (K · z) :=
    Replica.bm_comp (hk.blockDensity_joint G m) (measurable_id.prodMk measurable_const)
  exact integral_mono (μ := μ) (hf.mul col).int (hg.mul col).int fun p =>
    mul_le_mul_of_nonneg_right (fg p)
      ((hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight p z)

/-- The candidate continuation can only match via the actual
opposite law or via the excess of the candidate at the re-cut. -/
theorem Ground.recut_member_overlap (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ)
    {source opposite candidate : X → ℝ}
    (ha : BM source) (hb : BM opposite) (hc : BM candidate)
    (a0 : ∀ p, 0 ≤ source p) (b0 : ∀ p, 0 ≤ opposite p)
    (c0 : ∀ p, 0 ≤ candidate p) :
    let T := fun f => advanceWilsonDensity μ k h f m
    (∫ z, min (T source z) (T candidate z) ∂μ) ≤
      (∫ z, min (T source z) (T opposite z) ∂μ) +
      ∫ z, min (T source z) (T (wilsonMemberExcess candidate opposite) z) ∂μ := by
  intro T
  let owned := fun p => min (candidate p) (opposite p)
  let spill := wilsonMemberExcess candidate opposite
  have owned0 (p) : 0 ≤ owned p := le_min (c0 p) (b0 p)
  have ownedB : BM owned := by
    obtain ⟨C,hC⟩ := hc.2
    refine ⟨hc.1.min hb.1, C, fun p => ?_⟩
    rw [abs_of_nonneg (owned0 p)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC p))
  have spillB : BM spill := hc.sub ownedB
  have s0 (p) : 0 ≤ spill p := sub_nonneg.mpr (min_le_left _ _)
  have sum (z) : T candidate z = T owned z + T spill z := by
    have e : candidate = fun p => owned p + spill p := by
      funext p
      change candidate p = owned p + (candidate p - owned p)
      ring
    have E := hk.advanceWilsonDensity_add G ownedB spillB m z
    rw [← e] at E
    exact E
  let K := rowDensity μ (kpow μ k m) h
  have k0 (p z) : 0 ≤ K p z :=
    (hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight p z
  have pos (g : X → ℝ) (hg : ∀ p, 0 ≤ g p) (z) : 0 ≤ T g z :=
    integral_nonneg fun p => mul_nonneg (hg p) (k0 p z)
  have le := G.advance_owned_density_mono hk m ownedB hb (fun _ => min_le_right _ _)
  have A := hk.advanceWilsonDensity_bm G ha m
  have B := hk.advanceWilsonDensity_bm G hb m
  have C := hk.advanceWilsonDensity_bm G hc m
  have S := hk.advanceWilsonDensity_bm G spillB m
  have H := integral_mono (μ := μ) (A.int.inf C.int) ((A.int.inf B.int).add (A.int.inf S.int))
    (fun z => by
      change min (T source z) (T candidate z) ≤
        min (T source z) (T opposite z) + min (T source z) (T spill z)
      rw [sum z]
      exact (min_cut_budget (pos source a0 z) (pos owned owned0 z) (pos spill s0 z)).trans
        (add_le_add (min_le_min_left _ (le z)) le_rfl))
  change (∫ z, min (T source z) (T candidate z) ∂μ) ≤
    ∫ z, min (T source z) (T opposite z) + min (T source z) (T spill z) ∂μ at H
  rw [integral_add (f := fun z => min (T source z) (T opposite z))
    (g := fun z => min (T source z) (T spill z)) (A.int.inf B.int) (A.int.inf S.int)] at H
  exact H


/-- Split a candidate match at the actual re-cut. The opposite-owned
part receives the first share of the common child. Excess can be
charged only after filling the candidate's unused child mass. -/
theorem Ground.recut_candidate_ownership_split (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (m : ℕ) {source opposite candidate : X → ℝ}
    (ha : BM source) (hb : BM opposite) (hc : BM candidate)
    (a0 : ∀ p, 0 ≤ source p) (b0 : ∀ p, 0 ≤ opposite p) (c0 : ∀ p, 0 ≤ candidate p) :
    let T := advanceWilsonDensity μ k h
    let owned := fun p => min (candidate p) (opposite p)
    let excess := wilsonMemberExcess candidate opposite
    let full := fun z => min (T source m z) (T candidate m z)
    let paid := fun z => min (full z) (T owned m z)
    let lost := fun z => full z - paid z
    (∀ z, full z = paid z + lost z ∧
      lost z = max 0 (T excess m z - (T candidate m z - full z))) ∧
    (∀ z, paid z ≤ min (T source m z) (T opposite m z)) ∧
    (∀ z, ∀ p : ℝ, p ≤ full z → p ≤ T owned m z → p ≤ paid z) ∧
    (∀ p z, wilsonRecutLift μ k h source full m p z =
      wilsonRecutLift μ k h source paid m p z + wilsonRecutLift μ k h source lost m p z) ∧
    (∀ p z, 0 ≤ wilsonRecutLift μ k h owned paid m p z ∧
      wilsonRecutLift μ k h owned paid m p z ≤
        opposite p * rowDensity μ (kpow μ k m) h p z ∧
      0 ≤ wilsonRecutLift μ k h excess lost m p z) ∧
    (∀ z, (∫ p, wilsonRecutLift μ k h owned paid m p z ∂μ) = paid z ∧
      (∫ p, wilsonRecutLift μ k h excess lost m p z ∂μ) = lost z) := by
  intro T owned excess full paid lost
  have own0 (p) : 0 ≤ owned p := le_min (c0 p) (b0 p)
  have exc0 (p) : 0 ≤ excess p := sub_nonneg.mpr (min_le_left _ _)
  have ownB : BM owned := by
    obtain ⟨C,Cb⟩ := hc.2
    refine ⟨hc.1.min hb.1,C,fun p => ?_⟩
    rw [abs_of_nonneg (own0 p)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (Cb p))
  have excB : BM excess := hc.sub ownB
  let W := rowDensity μ (kpow μ k m) h
  have W0 (p z) : 0 ≤ W p z :=
    (hk.kpow_bounds (μ := μ) m).rowDensity_nonneg (G.kpow_ground hk m).weight p z
  have T0 (f : X → ℝ) (hf : ∀ p, 0 ≤ f p) (z : X) : 0 ≤ T f m z :=
    integral_nonneg fun p => mul_nonneg (hf p) (W0 p z)
  have full0 (z) : 0 ≤ full z := le_min (T0 source a0 z) (T0 candidate c0 z)
  have paid0 (z) : 0 ≤ paid z := le_min (full0 z) (T0 owned own0 z)
  have lost0 (z) : 0 ≤ lost z := sub_nonneg.mpr (min_le_left _ _)
  have fullB : BM full := by
    have A := hk.advanceWilsonDensity_bm G ha m
    have C := hk.advanceWilsonDensity_bm G hc m
    obtain ⟨U,hU⟩ := A.2
    refine ⟨A.1.min C.1,U,fun z => ?_⟩
    rw [abs_of_nonneg (full0 z)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hU z))
  have paidB : BM paid := by
    have O := hk.advanceWilsonDensity_bm G ownB m
    obtain ⟨U,hU⟩ := fullB.2
    refine ⟨fullB.1.min O.1,U,fun z => ?_⟩
    rw [abs_of_nonneg (paid0 z)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hU z))
  have lostB : BM lost := fullB.sub paidB
  have sum (z) : T candidate m z = T owned m z + T excess m z := by
    have e : candidate = fun p => owned p+excess p := by
      funext p
      change candidate p = owned p+(candidate p-owned p)
      ring
    have h := hk.advanceWilsonDensity_add G ownB excB m z
    rw [← e] at h
    exact h
  have lost_eq (z) : lost z = max 0 (T excess m z - (T candidate m z-full z)) := by
    change full z-min (full z) (T owned m z) = _
    rw [sum z]
    by_cases leg : full z ≤ T owned m z
    · rw [min_eq_left leg,sub_self,max_eq_left (by linarith only [leg])]
    · have h := le_of_not_ge leg
      rw [min_eq_right h,max_eq_right (by linarith only [h])]
      ring
  have lost_le (z) : lost z ≤ T excess m z := by
    rw [lost_eq]
    have spare : full z ≤ T candidate m z := min_le_right _ _
    exact max_le (T0 excess exc0 z) (by linarith only [spare])
  have L := G.recut_lift_child hk ownB paidB own0 paid0 (fun _ => min_le_right _ _)
  have R := G.recut_lift_child hk excB lostB exc0 lost0 lost_le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro z
    exact ⟨(add_sub_cancel _ _).symm, lost_eq z⟩
  · intro z
    exact le_min ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans
        (G.advance_owned_density_mono hk m ownB hb (fun _ => min_le_right _ _) z))
  · intro z p h₁ h₂
    exact le_min h₁ h₂
  · intro p z
    unfold wilsonRecutLift
    dsimp [lost]
    ring
  · intro p z
    exact ⟨(L.2.1 p z).1,(L.2.1 p z).2.trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (W0 p z)),(R.2.1 p z).1⟩
  · exact fun z => ⟨L.2.2 z,R.2.2 z⟩

/-- Only the excess needed to fill the selected match is deducted
from the gain of the original physical block. Unused candidate mass
is accounted for before an excess is charged. -/
theorem Ground.block_gain_after_recut_ownership (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X)
    {candidate : X → ℝ} (cb : BM candidate) (c0 : ∀ p, 0 ≤ candidate p) :
    let L := kpow μ k j
    let a := rowRemainder μ L h x y
    let b := rowRemainder μ L h y x
    let T := fun f => advanceWilsonDensity μ k h f m
    let full := fun z => min (T a z) (T candidate z)
    (∫ z, full z ∂μ) -
      (∫ z, max 0 (T (wilsonMemberExcess candidate b) z - (T candidate z - full z)) ∂μ) ≤
    rowCommon μ (kpow μ k (m+(j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L a b T full
  have ha := hk.block_residual_bm (μ := μ) G.weight x y j
  have hb := hk.block_residual_bm (μ := μ) G.weight y x j
  let owned := fun p => min (candidate p) (b p)
  let paid := fun z => min (full z) (T owned z)
  let lost := fun z => full z-paid z
  have a0 (p) : 0 ≤ a p := sub_nonneg.mpr (min_le_left _ _)
  have b0 (p) : 0 ≤ b p := sub_nonneg.mpr (min_le_left _ _)
  have H := G.recut_candidate_ownership_split hk m ha hb cb a0 b0 c0
  dsimp only at H
  have ownB : BM owned := by
    obtain ⟨C,hC⟩ := cb.2
    refine ⟨cb.1.min hb.1,C,fun p => ?_⟩
    rw [abs_of_nonneg (le_min (c0 p) (b0 p))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC p))
  have ia := (hk.advanceWilsonDensity_bm G ha m).int (μ := μ)
  have ib := (hk.advanceWilsonDensity_bm G hb m).int (μ := μ)
  have fullI : Integrable full μ := ia.inf (hk.advanceWilsonDensity_bm G cb m).int
  have paidI : Integrable paid μ := fullI.inf (hk.advanceWilsonDensity_bm G ownB m).int
  have budget := integral_mono paidI (ia.inf ib) H.2.1
  have shape (z : X) : lost z =
      max 0 (T (wilsonMemberExcess candidate b) z - (T candidate z - full z)) :=
    (H.1 z).2
  change _ - (∫ z, max 0 (T (wilsonMemberExcess candidate b) z - (T candidate z - full z)) ∂μ) ≤ _
  rw [← integral_congr_ae (Eventually.of_forall shape)]
  change _ - (∫ z, full z-paid z ∂μ) ≤ _
  rw [integral_sub fullI paidI,G.block_common_glue_mass hk j m x y]
  change _ ≤ rowCommon μ L h (x,y)+(∫ z,min (T a z) (T b z) ∂μ)-rowCommon μ L h (x,y)
  change (∫ z, paid z ∂μ) ≤ ∫ z,min (T a z) (T b z) ∂μ at budget
  linarith only [budget]

/-- A paid match with a candidate member must come from the true
opposite residual law up to the measured overlap with the excess.
This lifts ownership accounting to the original two blocks. -/
theorem Ground.block_gain_of_owned_recut_member (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X)
    {candidate : X → ℝ} (cb : BM candidate) (c0 : ∀ p, 0 ≤ candidate p) :
    let L := kpow μ k j
    let a := rowRemainder μ L h x y
    let b := rowRemainder μ L h y x
    let T := fun f => advanceWilsonDensity μ k h f m
    (∫ z, min (T a z) (T candidate z) ∂μ) -
      (∫ z, min (T a z) (T (wilsonMemberExcess candidate b) z) ∂μ) ≤
    rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L a b T
  have ha := hk.block_residual_bm (μ := μ) G.weight x y j
  have hb := hk.block_residual_bm (μ := μ) G.weight y x j
  have E := G.recut_member_overlap hk m ha hb cb
    (fun _ => sub_nonneg.mpr (min_le_left _ _))
    (fun _ => sub_nonneg.mpr (min_le_left _ _)) c0
  have G' := G.block_common_glue_mass hk j m x y
  change _ ≤ (∫ z, min (T a z) (T b z) ∂μ) + _ at E
  change rowCommon μ (kpow μ k (m + (j+1))) h (x,y) =
    rowCommon μ L h (x,y) + ∫ z, min (T a z) (T b z) ∂μ at G'
  linarith only [E,G']


/-- The Pisot ownership test in weighted form. A candidate is covered
by the actual opposite law and a different same-side member. The
same-side overlap is deducted from the candidate's paid match. -/
theorem Ground.block_gain_of_recut_member_cover (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (j m : ℕ) (x y : X)
    {candidate sameSide : X → ℝ}
    (cb : BM candidate) (c0 : ∀ p, 0 ≤ candidate p)
    (sb : BM sameSide) (s0 : ∀ p, 0 ≤ sameSide p) :
    let L := kpow μ k j
    let a := rowRemainder μ L h x y
    let b := rowRemainder μ L h y x
    let T := fun f => advanceWilsonDensity μ k h f m
    (∀ p, candidate p ≤ b p + sameSide p) →
    (∫ z, min (T a z) (T candidate z) ∂μ) -
      (∫ z, min (T a z) (T sameSide z) ∂μ) ≤
    rowCommon μ (kpow μ k (m + (j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  intro L a b T cover
  let spill := wilsonMemberExcess candidate b
  have hb := hk.block_residual_bm (μ := μ) G.weight y x j
  have b0 (p) : 0 ≤ b p := sub_nonneg.mpr (min_le_left _ _)
  have owned : BM (fun p => min (candidate p) (b p)) := by
    obtain ⟨C,hC⟩ := cb.2
    refine ⟨cb.1.min hb.1, C, fun p => ?_⟩
    change |min (candidate p) (b p)| ≤ C
    rw [abs_of_nonneg (le_min (c0 p) (b0 p))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC p))
  have sb' : BM spill := cb.sub owned
  have le (p) : spill p ≤ sameSide p := by
    change candidate p - min (candidate p) (b p) ≤ sameSide p
    rcases le_total (candidate p) (b p) with e | e
    · rw [min_eq_left e, sub_self]
      exact s0 p
    · rw [min_eq_right e]
      exact sub_le_iff_le_add.mpr (by linarith only [cover p])
  have tp := G.advance_owned_density_mono hk m sb' sb le
  have A := hk.advanceWilsonDensity_bm G (hk.block_residual_bm (μ := μ) G.weight x y j) m
  have B := hk.advanceWilsonDensity_bm G sb' m
  have C := hk.advanceWilsonDensity_bm G sb m
  have E := integral_mono (μ := μ) (A.int.inf B.int) (A.int.inf C.int)
    (fun z => min_le_min_left (T a z) (tp z))
  change (∫ z, min (T a z) (T spill z) ∂μ) ≤ (∫ z, min (T a z) (T sameSide z) ∂μ) at E
  exact (sub_le_sub_left E _).trans (G.block_gain_of_owned_recut_member hk j m x y cb c0)

/-- A common descendant of two owned branches remains common after
one more physical step. This is the measure version of extending a
Pisot match below its first common tile. -/
theorem Ground.advance_owned_overlap_mono (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {a b : X → ℝ} (ha : BM a) (hb : BM b) :
    Monotone (fun m : ℕ => ∫ z,
      min (advanceWilsonDensity μ k h a m z) (advanceWilsonDensity μ k h b m z) ∂μ) := by
  apply monotone_nat_of_le_succ
  intro m
  let A := advanceWilsonDensity μ k h a m
  let B := advanceWilsonDensity μ k h b m
  let c := fun z => min (A z) (B z)
  have Ab := hk.advanceWilsonDensity_bm G ha m
  have Bb := hk.advanceWilsonDensity_bm G hb m
  have cb : BM c := by
    obtain ⟨U,hU⟩ := Ab.2
    obtain ⟨V,hV⟩ := Bb.2
    refine ⟨Ab.1.min Bb.1,max U V,?_⟩
    intro z
    rcases le_total (A z) (B z) with le|le
    · change |min (A z) (B z)| ≤ _
      rw [min_eq_left le]
      exact (hU z).trans (le_max_left _ _)
    · change |min (A z) (B z)| ≤ _
      rw [min_eq_right le]
      exact (hV z).trans (le_max_right _ _)
  have row (z : X) : advanceWilsonDensity μ k h c 0 z ≤
      min (advanceWilsonDensity μ k h a (m+1) z) (advanceWilsonDensity μ k h b (m+1) z) := by
    have L := G.advance_owned_density_mono hk 0 cb Ab (fun _ => min_le_left _ _) z
    have R := G.advance_owned_density_mono hk 0 cb Bb (fun _ => min_le_right _ _) z
    rw [show advanceWilsonDensity μ k h A 0 z = advanceWilsonDensity μ k h a (m+1) z from
      G.advance_recut_then_child hk ha m z] at L
    rw [show advanceWilsonDensity μ k h B 0 z = advanceWilsonDensity μ k h b (m+1) z from
      G.advance_recut_then_child hk hb m z] at R
    exact le_min L R
  have bound := integral_mono (μ := μ) ((hk.advanceWilsonDensity_bm G cb 0).int)
    ((hk.advanceWilsonDensity_bm G ha (m+1)).int.inf (hk.advanceWilsonDensity_bm G hb (m+1)).int) row
  rw [G.advanceWilsonDensity_mass hk cb 0] at bound
  exact bound

/-- Each local type can pay at its own depth. At the maximum of
those depths the paid child densities add, with original ownership
checked against each of the two residual parents. -/
theorem Ground.block_gain_of_owned_matches_at_depths (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) {I : Type*} [Fintype I]
    (a b : I → X → ℝ) (ha : ∀ i, BM (a i)) (hb : ∀ i, BM (b i))
    (j : ℕ) (x y : X) (depth : I → ℕ) (K : ℕ) (depth_le : ∀ i, depth i ≤ K) :
    let L := kpow μ k j
    (∀ z, ∑ i, a i z ≤ rowRemainder μ L h x y z) →
    (∀ z, ∑ i, b i z ≤ rowRemainder μ L h y x z) →
    (∑ i, ∫ z, min (advanceWilsonDensity μ k h (a i) (depth i) z)
      (advanceWilsonDensity μ k h (b i) (depth i) z) ∂μ) ≤
      rowCommon μ (kpow μ k (K+(j+1))) h (x,y) - rowCommon μ L h (x,y) := by
  classical
  intro L left right
  let r := rowRemainder μ L h x y
  let s := rowRemainder μ L h y x
  let aK (i : I) := advanceWilsonDensity μ k h (a i) K
  let bK (i : I) := advanceWilsonDensity μ k h (b i) K
  let A := advanceWilsonDensity μ k h r K
  let B := advanceWilsonDensity μ k h s K
  let c (i : I) (z : X) := min (aK i z) (bK i z)
  have hr := hk.block_residual_bm (μ := μ) G.weight x y j
  have hs := hk.block_residual_bm (μ := μ) G.weight y x j
  have row (g : I → X → ℝ) (bg : ∀ i, BM (g i)) {f : X → ℝ} (bf : BM f)
      (budget : ∀ z, ∑ i, g i z ≤ f z) (z : X) :
      (∑ i, advanceWilsonDensity μ k h (g i) K z) ≤ advanceWilsonDensity μ k h f K z := by
    unfold advanceWilsonDensity
    let T := fun p => rowDensity μ (kpow μ k K) h p z
    have Tb : BM T := Replica.bm_comp (hk.blockDensity_joint G K)
      (measurable_id.prodMk measurable_const)
    rw [← integral_finsetSum Finset.univ (fun i _ => ((bg i).mul Tb).int)]
    apply integral_mono (integrable_finsetSum Finset.univ fun i _ => ((bg i).mul Tb).int)
      (bf.mul Tb).int
    intro p
    change (∑ i,g i p*T p) ≤ f p*T p
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (budget p)
      ((hk.kpow_bounds (μ := μ) K).rowDensity_nonneg (G.kpow_ground hk K).weight p z)
  have child (z : X) : (∑ i,c i z) ≤ min (A z) (B z) :=
    le_min ((Finset.sum_le_sum fun _ _ => min_le_left _ _).trans (row a ha hr left z))
      ((Finset.sum_le_sum fun _ _ => min_le_right _ _).trans (row b hb hs right z))
  have ci (i : I) : Integrable (c i) μ :=
    ((hk.advanceWilsonDensity_bm G (ha i) K).int.inf (hk.advanceWilsonDensity_bm G (hb i) K).int)
  have pay : (∑ i,∫ z,c i z ∂μ) ≤ ∫ z,min (A z) (B z) ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun i _ => ci i)]
    exact integral_mono (integrable_finsetSum Finset.univ fun i _ => ci i)
      ((hk.advanceWilsonDensity_bm G hr K).int.inf (hk.advanceWilsonDensity_bm G hs K).int) child
  have gain := G.block_common_glue_mass hk j K x y
  change _ = rowCommon μ L h (x,y)+(∫ z,min (A z) (B z) ∂μ) at gain
  rw [gain,add_sub_cancel_left]
  refine (Finset.sum_le_sum fun i _ => ?_).trans pay
  exact G.advance_owned_overlap_mono hk (ha i) (hb i) (depth_le i)


set_option maxHeartbeats 850000 in
/-- The vacuum pairing of a complete block can be evaluated from
either end of the same physical history. -/
theorem Ground.vacuum_block_pairing (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (j : ℕ) {f g : X → ℝ} (fb : BM f) (gb : BM g) :
    let P := ratio μ (kpow μ k j) h
    vac μ h (fun z => f z * P g z) = vac μ h (fun z => P f z * g z) := by
  intro P
  let K := kpow μ k j
  let T := rowDensity μ K h
  let H (x z : X) := (h x^2*f x)*T x z*g z
  have Hbm : BM (Function.uncurry H) :=
    (((Replica.bm_comp (G.sq_bm.mul fb) measurable_fst).mul (hk.blockDensity_joint G j)).mul
      (Replica.bm_comp gb measurable_snd))
  have left (x : X) : (∫ z,H x z ∂μ) = h x^2*(f x*P g x) := by
    have p : (∫ z,T x z*g z ∂μ) = P g x := integral_rowDensity_mul h g x
    have e (z : X) : H x z = (h x^2*f x)*(T x z*g z) := by unfold H; ring
    simp_rw [e]
    rw [integral_const_mul,p]
    ring
  have right (z : X) : (∫ x,H x z ∂μ) = h z^2*(P f z*g z) := by
    change (∫ x,(h x^2*f x)*T x z*g z ∂μ) = _
    rw [integral_mul_const,show (∫ x,(h x^2*f x)*T x z ∂μ) =
        advanceWilsonDensity μ k h (fun x => h x^2*f x) j z from rfl,
      G.vacuum_density_recut hk symm j f z]
    ring
  have pair := integral_integral_swap (f := H) (Hbm.int (μ := μ.prod μ))
  simp_rw [left,right] at pair
  unfold vac
  rw [pair]

/-- The parent source that remains after subtracting the shared
part of the two pinned rows. No localization is imposed here. -/
def averagedPinnedSignedParent (ν : Measure X) (w : X × X → ℝ) (x : X) : ℝ :=
  ∫ y,w (x,y)-w (y,x) ∂ν

theorem averaged_pinned_signed_parent_bm {ν : Measure X} [IsProbabilityMeasure ν]
    {w : X × X → ℝ} (wb : BM w) :
    BM (averagedPinnedSignedParent ν w) := by
  have pair := wb.sub (Replica.bm_comp wb measurable_swap)
  obtain ⟨B,hB⟩ := pair.2
  refine ⟨pair.1.stronglyMeasurable.integral_prod_right'.measurable,B,?_⟩
  intro x
  exact abs_integral_le_integral_abs.trans (by
    have bx : BM (fun y => w (x,y)-w (y,x)) :=
      Replica.bm_comp pair (measurable_const.prodMk measurable_id)
    have q := integral_mono bx.int.abs (integrable_const (μ := ν) B) (fun y => hB (x,y))
    simpa only [integral_const,probReal_univ,one_smul] using q)

/-- The two orientations have the same parent mass. -/
theorem averaged_pinned_signed_parent_mean_zero {ν : Measure X} [IsProbabilityMeasure ν]
    {w : X × X → ℝ} (wb : BM w) :
    ∫ x, averagedPinnedSignedParent ν w x ∂ν = 0 := by
  have sw : BM (w ∘ Prod.swap) := Replica.bm_comp wb measurable_swap
  change (∫ x,∫ y,w (x,y)-(w ∘ Prod.swap) (x,y) ∂ν ∂ν) = 0
  rw [← integral_prod _ ((wb.sub sw).int (μ := ν.prod ν)),
    integral_sub wb.int sw.int]
  have pres : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
    Measure.measurePreserving_swap
  rw [show (∫ p : X × X,(w ∘ Prod.swap) p ∂ν.prod ν) = ∫ p : X × X,w p ∂ν.prod ν from
    pres.integral_comp' (f := MeasurableEquiv.prodComm) w,sub_self]

set_option maxHeartbeats 1300000 in
/-- Once their shared branch is removed, the actual averaged
remainders carry only the block transport of the signed parent.
This cancellation is on the original vacuum, before approximating
any stencil. -/
theorem Ground.averaged_pinned_signed_iterate_ae (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h)
    (symm : ∀ x y, k x y = k y x) (j : ℕ) {w : X × X → ℝ} (wb : BM w)
    (w0 : ∀ p, 0 ≤ w p) (w1 : ∀ p, w p ≤ 1) :
    let ν := wilsonVacuumLaw μ h
    let F := averagedPinnedSignedParent ν w
    (fun z => averagedPinnedSelector μ k h j w z -
        averagedPinnedSelector μ k h j (w ∘ Prod.swap) z) =ᵐ[ν]
      ((ratio μ k h)^[j+1]) F := by
  intro ν F
  let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  let a := averagedPinnedSelector μ k h j w
  let b := averagedPinnedSelector μ k h j (w ∘ Prod.swap)
  let K := kpow μ k j
  let P := ratio μ K h
  have Fb : BM F := averaged_pinned_signed_parent_bm wb
  have ws : BM (w ∘ Prod.swap) := Replica.bm_comp wb measurable_swap
  have ab : BM a := (G.averaged_pinned_selector hk symm j wb w0 w1).1
  have bb : BM b := (G.averaged_pinned_selector hk symm j ws (fun p => w0 p.swap) (fun p => w1 p.swap)).1
  let B := hk.kpow_bounds (μ := μ) j
  let G' := G.kpow_ground hk j
  have Pb (g : X → ℝ) (gb : BM g) : BM (P g) := B.ratio_bm G'.weight gb
  have calcRead (g : X → ℝ) (gb : BM g) :
      (∫ z,(a z-b z)*g z ∂ν) = ∫ z,P F z*g z ∂ν := by
    have read : vac μ h (fun z => (a z-b z)*g z) =
        ∫ p : X × X,w p*(P g p.1-P g p.2) ∂ν.prod ν :=
      G.averaged_pinned_selector_readout hk j wb gb
    rw [G.wilson_vacuum_integral ((ab.sub bb).mul gb),G.wilson_vacuum_integral ((Pb F Fb).mul gb),
      ← G.vacuum_block_pairing hk symm j Fb gb, read,
      ← G.wilson_vacuum_integral (Fb.mul (Pb g gb))]
    let Q := P g
    have eqb := Pb g gb
    have u : BM (fun p : X × X => w p*Q p.1) := wb.mul (Replica.bm_comp eqb measurable_fst)
    have v : BM (fun p : X × X => w p*Q p.2) := wb.mul (Replica.bm_comp eqb measurable_snd)
    have swap : (∫ p : X × X,w p*Q p.2 ∂ν.prod ν) =
        ∫ p : X × X,w p.swap*Q p.1 ∂ν.prod ν := by
      have pres : MeasurePreserving (@Prod.swap X X) (ν.prod ν) (ν.prod ν) :=
        Measure.measurePreserving_swap
      symm
      exact pres.integral_comp' (f := MeasurableEquiv.prodComm) (fun p : X × X => w p*Q p.2)
    have J : BM (fun p : X × X => (w p-w p.swap)*Q p.1) :=
      (wb.sub ws).mul (Replica.bm_comp eqb measurable_fst)
    change (∫ p : X × X,w p*(Q p.1-Q p.2) ∂ν.prod ν) = _
    simp_rw [mul_sub]
    have revB : BM (fun p : X × X => w p.swap*Q p.1) := ws.mul (Replica.bm_comp eqb measurable_fst)
    rw [integral_sub u.int v.int,swap,← integral_sub
      (f := fun p : X × X => w p*Q p.1) (g := fun p : X × X => w p.swap*Q p.1) u.int revB.int]
    simp_rw [← sub_mul]
    rw [integral_prod _ (J.int (μ := ν.prod ν))]
    simp_rw [integral_mul_const]
    rfl
  let D (z : X) := a z-b z-P F z
  have Db : BM D := (ab.sub bb).sub (Pb F Fb)
  have sq0 : (∫ z,D z*D z ∂ν) = 0 := by
    have eq := calcRead D Db
    have e (z) : D z*D z = (a z-b z)*D z-(P F z)*D z := by unfold D; ring
    simp_rw [e]
    rw [integral_sub ((ab.sub bb).mul Db).int ((Pb F Fb).mul Db).int,eq,sub_self]
  have vanish : ∀ᵐ z ∂ν, D z*D z = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z => mul_self_nonneg (D z)) (Db.mul Db).int).1 sq0
  rw [← G.kpow_ratio_eq_iterate hk Fb]
  filter_upwards [vanish] with z hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

set_option maxHeartbeats 1300000 in
/-- An even reversible block can change a bounded source only by
the square root of the vacuum norm it spends. This bounds the
error in reusing the original local source at a later cut. -/
theorem Ground.even_block_vacuum_drift (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {f : X → ℝ} (fb : BM f) (j : ℕ) :
    let ν := wilsonVacuumLaw μ h
    let f' := ((ratio μ k h)^[2*j]) f
    (∫ z, |f z-f' z| ∂ν)^2 ≤ vac μ h (fun z => f z^2)-vac μ h (fun z => f' z^2) := by
  intro ν f'
  let _ : IsProbabilityMeasure ν := G.wilson_vacuum_probability
  cases j with
  | zero =>
    have eq : f' = f := rfl
    simp [eq]
  | succ j =>
    let K := kpow μ k j
    let P := ratio μ K h
    let B := hk.kpow_bounds (μ := μ) j
    let G' := G.kpow_ground hk j
    let g := P f
    have gb : BM g := B.ratio_bm G'.weight fb
    have gb' : BM (P g) := B.ratio_bm G'.weight gb
    have two : f' = P g := by
      have e : 2*(j+1) = (j+1)+(j+1) := by omega
      dsimp only [f']
      rw [e,Function.iterate_add_apply,← G.kpow_ratio_eq_iterate hk fb,← G.kpow_ratio_eq_iterate hk gb]
    have loss := G'.vacuum_replica_loss B (hk.kpow_reversible (μ := μ) symm j) gb
    have loss0 : 0 ≤ vac μ h (replicaLoss μ K h g) := by
      unfold vac replicaLoss
      refine div_nonneg (integral_nonneg fun x => ?_) G.sq_int_pos.le
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun y => integral_nonneg fun z =>
        mul_nonneg (mul_nonneg (B.rowDensity_nonneg G'.weight x y)
          (B.rowDensity_nonneg G'.weight x z)) (sq_nonneg _))
    have cross : (∫ z,f z*P g z ∂ν) = ∫ z,g z*g z ∂ν := by
      rw [G.wilson_vacuum_integral (fb.mul gb'),G.wilson_vacuum_integral (gb.mul gb)]
      exact G.vacuum_block_pairing hk symm j fb gb
    let A (z : X) := |f z-P g z|
    have Ab : BM A := by
      let D := fb.sub gb'
      obtain ⟨C,cap⟩ := D.2
      exact ⟨D.1.abs,C,fun z => by simpa only [A,abs_abs] using cap z⟩
    let c := ∫ z,A z ∂ν
    have CS : c^2 ≤ ∫ z,A z*A z ∂ν := by
      have nonneg : 0 ≤ ∫ z,(A z-c)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
      have e (z) : (A z-c)^2 = (A z*A z-2*c*A z)+c^2 := by ring
      simp_rw [e] at nonneg
      rw [integral_add (f := fun z => A z*A z-2*c*A z)
          ((Ab.mul Ab).int.sub (Ab.int.const_mul (2*c))) (integrable_const _),
        integral_sub (f := fun z => A z*A z) (g := fun z => 2*c*A z)
          (Ab.mul Ab).int (Ab.int.const_mul (2*c)),integral_const_mul] at nonneg
      simp only [integral_const,probReal_univ,one_smul] at nonneg
      change 0 ≤ (∫ z,A z*A z ∂ν)-2*c*c+c^2 at nonneg
      nlinarith only [nonneg]
    have square : (∫ z,A z*A z ∂ν) =
        vac μ h (fun z => f z^2)-2*vac μ h (fun z => g z*g z)+vac μ h (fun z => P g z^2) := by
      have e (z) : A z*A z = (f z*f z-2*(f z*P g z))+(P g z*P g z) := by
        unfold A
        rw [← pow_two, sq_abs]
        ring
      simp_rw [e]
      rw [integral_add (f := fun z => f z*f z-2*(f z*P g z))
          ((fb.mul fb).int.sub ((fb.mul gb').int.const_mul 2)) (gb'.mul gb').int,
        integral_sub (f := fun z => f z*f z) (g := fun z => 2*(f z*P g z))
          (fb.mul fb).int ((fb.mul gb').int.const_mul 2),integral_const_mul,cross,
        G.wilson_vacuum_integral (fb.mul fb),G.wilson_vacuum_integral (gb.mul gb),
        G.wilson_vacuum_integral (gb'.mul gb')]
      simp only [pow_two]
    rw [two]
    change c^2 ≤ _
    rw [square] at CS
    linarith only [CS,loss,loss0]

end
end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped Quaternion BigOperators

noncomputable section

variable {n : Side} {a : Axis}

/-- The density received at the new boundary from an arbitrary
incoming density in the common temporal chart. -/
def temporalBoundaryDensity (β : ℝ) (f : Leaf SUtwo a n → ℝ) (Z : Leaf SUtwo a n) : ℝ :=
  ∫ X, f X * temporalRow β X Z ∂trans n SUtwo a

/-- The same physical one-cut propagation used by the block law. -/
theorem temporalBoundaryDensity_eq (β : ℝ) (f : Leaf SUtwo a n → ℝ) :
    temporalBoundaryDensity β f =
      advanceWilsonDensity (trans n SUtwo a) (fun X Y => Slice.weight a β X Y 1)
        (top (trans n SUtwo a) (heatR a β)) f 0 := by
  funext Z
  unfold temporalBoundaryDensity advanceWilsonDensity
  simp_rw [kpow, temporal_row_ground_density]

/-- Changing the glued boundary changes source odds through the
mixed Wilson action only. In particular all source-independent
terminal endpoint factors cancel out of the odds comparison. -/
theorem temporal_boundary_odds_cross {β : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g) (Y Z : Leaf SUtwo a n) :
    temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y -
      temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z =
      ∫ p : Leaf SUtwo a n × Leaf SUtwo a n,
        (f p.1 * temporalRow β p.1 Y) * (g p.2 * temporalRow β p.2 Z) *
          (Real.exp (-β * stripContact p.1 p.2 Y Z) - 1) ∂((trans n SUtwo a).prod (trans n SUtwo a)) := by
  have joint : BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) :=
    temporal_row_bm_joint (a := a) (n := n) hβ
  have col (W : Leaf SUtwo a n) : BM (fun X => temporalRow β X W) :=
    Replica.bm_comp joint (φ := fun X : Leaf SUtwo a n => (X,W))
      (measurable_id.prodMk measurable_const)
  let μ := trans n SUtwo a
  let F (W X : Leaf SUtwo a n) := f X * temporalRow β X W
  let G (W X : Leaf SUtwo a n) := g X * temporalRow β X W
  change (∫ X, F Z X ∂μ) * (∫ X, G Y X ∂μ) - (∫ X, F Y X ∂μ) * (∫ X, G Z X ∂μ) = _
  rw [← integral_prod_mul (F Z) (G Y), ← integral_prod_mul (F Y) (G Z)]
  rw [← integral_sub (((hf.mul (col Z)).int).mul_prod (hg.mul (col Y)).int)
    (((hf.mul (col Y)).int).mul_prod (hg.mul (col Z)).int)]
  apply integral_congr_ae
  filter_upwards with p
  change F Z p.1 * G Y p.2 - F Y p.1 * G Z p.2 = _
  unfold F G
  rw [show f p.1 * temporalRow β p.1 Z * (g p.2 * temporalRow β p.2 Y) =
      f p.1 * g p.2 * (temporalRow β p.1 Z * temporalRow β p.2 Y) by ring,
    temporal_cross_cost]
  ring

/-- A boundary edit cannot change the relative source odds if on each
edited link the two incoming supports agree. This condition is
transported through the actual densities, including the exterior. -/
theorem temporal_boundary_odds_unchanged_of_disjoint {β : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g) (Y Z : Leaf SUtwo a n)
    (agree : ∀ X W, f X ≠ 0 → g W ≠ 0 → ∀ e, X e = W e ∨ Y e = Z e) :
    temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y =
      temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z := by
  apply sub_eq_zero.mp
  rw [temporal_boundary_odds_cross hβ hf hg]
  have hz (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      (f p.1 * temporalRow β p.1 Y) * (g p.2 * temporalRow β p.2 Z) *
          (Real.exp (-β * stripContact p.1 p.2 Y Z) - 1) = 0 := by
    by_cases hF : f p.1 = 0
    · simp [hF]
    by_cases hG : g p.2 = 0
    · simp [hG]
    simp [strip_contact_zero_of_disjoint (agree p.1 p.2 hF hG)]
  simp_rw [hz, integral_zero]

/-- A mixed action bound on the opposite-source ancestors compares the
odds in both directions. The total plaquette action of either history
does not enter this comparison. -/
theorem temporal_boundary_odds_compare {β : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W)
    (Y Z : Leaf SUtwo a n) (B : ℝ)
    (contact : ∀ X W, f X ≠ 0 → g W ≠ 0 → |β * stripContact X W Y Z| ≤ B) :
    Real.exp (-B) * (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) ≤
        temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y ∧
      temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y ≤
        Real.exp B * (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) := by
  let μ := trans n SUtwo a
  let d (p : Leaf SUtwo a n × Leaf SUtwo a n) :=
    (f p.1 * temporalRow β p.1 Y) * (g p.2 * temporalRow β p.2 Z)
  let c (p : Leaf SUtwo a n × Leaf SUtwo a n) :=
    (f p.1 * temporalRow β p.1 Z) * (g p.2 * temporalRow β p.2 Y)
  have joint : BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) :=
    temporal_row_bm_joint (a := a) (n := n) hβ
  have col (W : Leaf SUtwo a n) : BM (fun X => temporalRow β X W) :=
    Replica.bm_comp joint (φ := fun X : Leaf SUtwo a n => (X,W))
      (measurable_id.prodMk measurable_const)
  have hi : Integrable d (μ.prod μ) := ((hf.mul (col Y)).int).mul_prod (hg.mul (col Z)).int
  have hj : Integrable c (μ.prod μ) := ((hf.mul (col Z)).int).mul_prod (hg.mul (col Y)).int
  have row (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight X W
  have track (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      Real.exp (-B) * d p ≤ c p ∧ c p ≤ Real.exp B * d p := by
    by_cases hF : f p.1 = 0
    · simp [c,d,hF]
    by_cases hG : g p.2 = 0
    · simp [c,d,hG]
    have d0 : 0 ≤ d p := mul_nonneg (mul_nonneg (f0 _) (row _ _)) (mul_nonneg (g0 _) (row _ _))
    have hc : c p = Real.exp (-β * stripContact p.1 p.2 Y Z) * d p := by
      unfold c d
      rw [show f p.1 * temporalRow β p.1 Z * (g p.2 * temporalRow β p.2 Y) =
          f p.1 * g p.2 * (temporalRow β p.1 Z * temporalRow β p.2 Y) by ring,
        temporal_cross_cost]
      ring
    obtain ⟨hlo,hhi⟩ := abs_le.mp (contact p.1 p.2 hF hG)
    rw [hc]
    exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) d0,
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) d0⟩
  have h₁ := integral_mono (hi.const_mul (Real.exp (-B))) hj (fun p => (track p).1)
  have h₂ := integral_mono hj (hi.const_mul (Real.exp B)) (fun p => (track p).2)
  rw [integral_const_mul] at h₁ h₂
  have ed : (∫ p, d p ∂(μ.prod μ)) =
      temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z :=
    integral_prod_mul (μ := μ) (ν := μ)
      (fun X => f X * temporalRow β X Y) (fun W => g W * temporalRow β W Z)
  have ec : (∫ p, c p ∂(μ.prod μ)) =
      temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y :=
    integral_prod_mul (μ := μ) (ν := μ)
      (fun X => f X * temporalRow β X Z) (fun W => g W * temporalRow β W Y)
  rw [ed,ec] at h₁ h₂
  exact ⟨h₁,h₂⟩

private theorem source_prediction_change_of_odds {r s r' s' M : ℝ}
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) (r'0 : 0 ≤ r') (s'0 : 0 ≤ s')
    (h : 0 < r+s) (h' : 0 < r'+s') (hm : 1 ≤ M)
    (up : r'*s ≤ M*(r*s')) (down : r*s' ≤ M*(r'*s)) :
    |wilsonSourcePrediction r' s' - wilsonSourcePrediction r s| ≤
      ((M-1)/2) * (1 - (wilsonSourcePrediction r s)^2) := by
  let p := r/(r+s)
  let q := r'/(r'+s')
  have p0 : 0 ≤ p := div_nonneg r0 h.le
  have p1 : p ≤ 1 := (div_le_one h).2 (by linarith)
  have q0 : 0 ≤ q := div_nonneg r'0 h'.le
  have q1 : q ≤ 1 := (div_le_one h').2 (by linarith)
  have a : q*(1-p) = r'*s/((r'+s')*(r+s)) := by
    dsimp only [q,p]
    field_simp
    ring
  have b : p*(1-q) = r*s'/((r'+s')*(r+s)) := by
    dsimp only [q,p]
    field_simp
    ring
  have up' : q*(1-p) ≤ M * (p*(1-q)) := by
    rw [a,b]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right up (mul_pos h' h).le
  have down' : p*(1-q) ≤ M * (q*(1-p)) := by
    rw [a,b]
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right down (mul_pos h' h).le
  have diff : |q-p| ≤ (M-1)* (p*(1-p)) := by
    rcases le_total p q with hpq|hqp
    · rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
      have e : p*(1-q) ≤ p*(1-p) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hpq 1) p0
      have i := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hm)
      nlinarith only [i,up']
    · rw [abs_of_nonpos (sub_nonpos.mpr hqp)]
      have e : q*(1-p) ≤ p*(1-p) :=
        mul_le_mul_of_nonneg_right hqp (sub_nonneg.mpr p1)
      have i := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hm)
      nlinarith only [i,down']
  have P : wilsonSourcePrediction r s = 2*p-1 := by
    unfold wilsonSourcePrediction p
    field_simp
    ring
  have Q : wilsonSourcePrediction r' s' = 2*q-1 := by
    unfold wilsonSourcePrediction q
    field_simp
    ring
  rw [P,Q, show 2*q-1-(2*p-1) = 2*(q-p) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [diff]

/-- On a live boundary, changing the recovered source sign costs
conditional variance even when individual likelihood changes are
large. The multiplier depends only on the mixed action of the edit. -/
theorem temporal_boundary_prediction_change {β B : ℝ} (hβ : 0 ≤ β) (B0 : 0 ≤ B)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W) (Y Z : Leaf SUtwo a n)
    (contact : ∀ X W, f X ≠ 0 → g W ≠ 0 → |β * stripContact X W Y Z| ≤ B)
    (hY : 0 < temporalBoundaryDensity β f Y + temporalBoundaryDensity β g Y)
    (hZ : 0 < temporalBoundaryDensity β f Z + temporalBoundaryDensity β g Z) :
    let P := fun U => wilsonSourcePrediction (temporalBoundaryDensity β f U)
      (temporalBoundaryDensity β g U)
    |P Z - P Y| ≤ ((Real.exp B - 1)/2) * (1 - (P Y)^2) := by
  have row (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight X W
  have density (v : Leaf SUtwo a n → ℝ) (v0 : ∀ X, 0 ≤ v X) (U : Leaf SUtwo a n) :
      0 ≤ temporalBoundaryDensity β v U :=
    integral_nonneg fun X => mul_nonneg (v0 X) (row X U)
  obtain ⟨lo,hi⟩ := temporal_boundary_odds_compare hβ hf hg f0 g0 Y Z B contact
  rw [Real.exp_neg, ← div_eq_inv_mul] at lo
  have lo' := (div_le_iff₀ (Real.exp_pos B)).mp lo
  exact source_prediction_change_of_odds (density f f0 Y) (density g g0 Y)
    (density f f0 Z) (density g g0 Z) hY hZ (Real.one_le_exp B0) hi (by simpa [mul_comm] using lo')

/-- The mean mixed seam action under the actual two ancestor laws
conditioned on their indicated endpoints. -/
def temporalMeanContact (β : ℝ) (f g : Leaf SUtwo a n → ℝ) (Y Z : Leaf SUtwo a n) : ℝ :=
  (∫ p : Leaf SUtwo a n × Leaf SUtwo a n,
    (f p.1 * temporalRow β p.1 Y) * (g p.2 * temporalRow β p.2 Z) *
      (β * stripContact p.1 p.2 Y Z) ∂((trans n SUtwo a).prod (trans n SUtwo a))) /
    (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z)

theorem stripContact_bm (β : ℝ) (Y Z : Leaf SUtwo a n) :
    BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => β * stripContact p.1 p.2 Y Z) := by
  let Q (e : Tile a n) : Leaf SUtwo a n → ℍ[ℝ] := fun X => Orient.lift (X e)
  have q (e : Tile a n) : Continuous (Q e) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  have cont : Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n =>
      β * stripContact p.1 p.2 Y Z) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ =>
      (((q e).comp continuous_fst).sub ((q e).comp continuous_snd)).inner continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_univ.image cont.abs).bddAbove
  exact ⟨cont.measurable,C,fun p => hC ⟨p,Set.mem_univ _,rfl⟩⟩

/-- Applying the exponential tangent inequality under the two actual
ancestor laws gives the crossed-odds lower bound using just their mean
mixed action. No bound over their entire support is required. -/
theorem temporal_boundary_odds_mean_lower {β : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W)
    (Y Z : Leaf SUtwo a n) :
    Real.exp (-temporalMeanContact β f g Y Z) *
        (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) ≤
      temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y := by
  let ν := trans n SUtwo a
  let μ := ν.prod ν
  let d (p : Leaf SUtwo a n × Leaf SUtwo a n) :=
    (f p.1 * temporalRow β p.1 Y) * (g p.2 * temporalRow β p.2 Z)
  let c (p : Leaf SUtwo a n × Leaf SUtwo a n) :=
    (f p.1 * temporalRow β p.1 Z) * (g p.2 * temporalRow β p.2 Y)
  let v (p : Leaf SUtwo a n × Leaf SUtwo a n) := β * stripContact p.1 p.2 Y Z
  let m := temporalMeanContact β f g Y Z
  let D := temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z
  let C := temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y
  have joint : BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) :=
    temporal_row_bm_joint (a := a) (n := n) hβ
  have col (W : Leaf SUtwo a n) : BM (fun X => temporalRow β X W) :=
    Replica.bm_comp joint (φ := fun X : Leaf SUtwo a n => (X,W))
      (measurable_id.prodMk measurable_const)
  have row (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _
  have d0 (p : Leaf SUtwo a n × Leaf SUtwo a n) : 0 ≤ d p :=
    mul_nonneg (mul_nonneg (f0 _) (row _ _)) (mul_nonneg (g0 _) (row _ _))
  have c0 (p : Leaf SUtwo a n × Leaf SUtwo a n) : 0 ≤ c p :=
    mul_nonneg (mul_nonneg (f0 _) (row _ _)) (mul_nonneg (g0 _) (row _ _))
  have db : BM d :=
    (Replica.bm_comp (hf.mul (col Y)) measurable_fst).mul
      (Replica.bm_comp (hg.mul (col Z)) measurable_snd)
  have cb : BM c :=
    (Replica.bm_comp (hf.mul (col Z)) measurable_fst).mul
      (Replica.bm_comp (hg.mul (col Y)) measurable_snd)
  have vb : BM v := stripContact_bm β Y Z
  have ed : (∫ p, d p ∂μ) = D :=
    integral_prod_mul (μ := ν) (ν := ν)
      (fun X => f X * temporalRow β X Y) (fun W => g W * temporalRow β W Z)
  have ec : (∫ p, c p ∂μ) = C :=
    integral_prod_mul (μ := ν) (ν := ν)
      (fun X => f X * temporalRow β X Z) (fun W => g W * temporalRow β W Y)
  have em : m = (∫ p, d p * v p ∂μ) / D := rfl
  by_cases hD : D = 0
  · change Real.exp (-m) * D ≤ C
    rw [hD,mul_zero,← ec]
    exact integral_nonneg c0
  have he (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      c p = Real.exp (-(v p)) * d p := by
    unfold c d v
    rw [show f p.1 * temporalRow β p.1 Z * (g p.2 * temporalRow β p.2 Y) =
        f p.1 * g p.2 * (temporalRow β p.1 Z * temporalRow β p.2 Y) by ring,
      temporal_cross_cost, neg_mul]
    ring
  have local_le (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      (1+m) * d p - d p * v p ≤ Real.exp m * c p := by
    rw [he, show Real.exp m * (Real.exp (-v p) * d p) = Real.exp (m-v p) * d p by
      rw [← mul_assoc, ← Real.exp_add]; rfl]
    have le := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m-v p)) (d0 p)
    change (m - v p + 1) * d p ≤ Real.exp (m - v p) * d p at le
    nlinarith only [le]
  have H : (∫ p, (1+m) * d p - d p * v p ∂μ) ≤ ∫ p, Real.exp m * c p ∂μ :=
    integral_mono ((db.int.const_mul (1+m)).sub (db.mul vb).int)
      (cb.int.const_mul (Real.exp m)) local_le
  rw [integral_sub (db.int.const_mul (1+m)) (db.mul vb).int, integral_const_mul,
    integral_const_mul, ed, ec] at H
  have hmean : (∫ p, d p * v p ∂μ) = m * D :=
    (div_eq_iff hD).mp em.symm
  rw [hmean] at H
  have l : D ≤ Real.exp m * C := by nlinarith only [H]
  change Real.exp (-m) * D ≤ C
  have u := mul_le_mul_of_nonneg_left l (Real.exp_pos (-m)).le
  rwa [show Real.exp (-m) * (Real.exp m * C) = C by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]] at u

/-- The forward and crossed conditional means control both directions
of the odds change, even when large individual actions occur. -/
theorem temporal_boundary_odds_mean_compare {β B : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W)
    (Y Z : Leaf SUtwo a n)
    (mf : temporalMeanContact β f g Y Z ≤ B)
    (mr : temporalMeanContact β f g Z Y ≤ B) :
    Real.exp (-B) * (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) ≤
        temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y ∧
      temporalBoundaryDensity β f Z * temporalBoundaryDensity β g Y ≤
        Real.exp B * (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) := by
  have row (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight _ _
  have p (v : Leaf SUtwo a n → ℝ) (v0 : ∀ X, 0 ≤ v X) (U : Leaf SUtwo a n) :
      0 ≤ temporalBoundaryDensity β v U :=
    integral_nonneg fun X => mul_nonneg (v0 X) (row X U)
  constructor
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg mf))
      (mul_nonneg (p f f0 Y) (p g g0 Z))).trans (temporal_boundary_odds_mean_lower hβ hf hg f0 g0 Y Z)
  · have lo := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg mr))
        (mul_nonneg (p f f0 Z) (p g g0 Y))).trans (temporal_boundary_odds_mean_lower hβ hf hg f0 g0 Z Y)
    rw [Real.exp_neg, ← div_eq_inv_mul] at lo
    simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos B)).mp lo

/-- Project an individual link of the conditional ancestor onto a
specified change at the endpoint. -/
def temporalConditionalLinkMean (β : ℝ) (f : Leaf SUtwo a n → ℝ)
    (Y : Leaf SUtwo a n) (e : Tile a n) (direction : ℍ[ℝ]) : ℝ :=
  (∫ X, f X * temporalRow β X Y * inner ℝ (Orient.lift (X e) : ℍ[ℝ]) direction
    ∂trans n SUtwo a) / temporalBoundaryDensity β f Y

/-- The exact mean action reduces to local projected means of each
ancestor separately. This uses conditional independence of the two
replicas and places no independence condition on links inside a replica. -/
theorem temporal_mean_contact_link_means {β : ℝ} (hβ : 0 ≤ β)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g) (Y Z : Leaf SUtwo a n)
    (hF : temporalBoundaryDensity β f Y ≠ 0) (hG : temporalBoundaryDensity β g Z ≠ 0) :
    let d (e : Tile a n) := (Orient.lift (Y e) : ℍ[ℝ]) - (Orient.lift (Z e) : ℍ[ℝ])
    temporalMeanContact β f g Y Z =
      β * ∑ e, (temporalConditionalLinkMean β f Y e (d e) -
        temporalConditionalLinkMean β g Z e (d e)) := by
  intro d
  let ν := trans n SUtwo a
  let F X := f X * temporalRow β X Y
  let G W := g W * temporalRow β W Z
  let q (e : Tile a n) (X : Leaf SUtwo a n) :=
    inner ℝ (Orient.lift (X e) : ℍ[ℝ]) (d e)
  have joint : BM (fun p : Leaf SUtwo a n × Leaf SUtwo a n => temporalRow β p.1 p.2) :=
    temporal_row_bm_joint (a := a) (n := n) hβ
  have col (W : Leaf SUtwo a n) : BM (fun X => temporalRow β X W) :=
    Replica.bm_comp joint (φ := fun X : Leaf SUtwo a n => (X,W))
      (measurable_id.prodMk measurable_const)
  have bF : BM F := hf.mul (col Y)
  have bG : BM G := hg.mul (col Z)
  have bq (e : Tile a n) : BM (q e) := by
    have cc : Continuous (q e) :=
      ((continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)).inner continuous_const
    obtain ⟨C,hC⟩ := (isCompact_univ.image cc.abs).bddAbove
    exact ⟨cc.measurable,C,fun p => hC ⟨p,Set.mem_univ _,rfl⟩⟩
  let term (e : Tile a n) (p : Leaf SUtwo a n × Leaf SUtwo a n) :=
    (F p.1 * q e p.1) * G p.2 - F p.1 * (G p.2 * q e p.2)
  have term_i (e : Tile a n) : Integrable (term e) (ν.prod ν) :=
    (((bF.mul (bq e)).int (μ := ν)).mul_prod bG.int).sub
      (bF.int.mul_prod ((bG.mul (bq e)).int (μ := ν)))
  have point (p : Leaf SUtwo a n × Leaf SUtwo a n) :
      F p.1 * G p.2 * (β * stripContact p.1 p.2 Y Z) = β * ∑ e, term e p := by
    unfold stripContact
    simp only [inner_sub_left, Finset.mul_sum, term, q, d]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have eval (e : Tile a n) :
      (∫ p, term e p ∂(ν.prod ν)) /
          (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) =
        temporalConditionalLinkMean β f Y e (d e) -
          temporalConditionalLinkMean β g Z e (d e) := by
    unfold term
    rw [integral_sub (((bF.mul (bq e)).int (μ := ν)).mul_prod bG.int)
      (bF.int.mul_prod ((bG.mul (bq e)).int (μ := ν))),
      integral_prod_mul (fun X => F X * q e X) G, integral_prod_mul F (fun X => G X * q e X)]
    change ((∫ X, F X * q e X ∂ν) * temporalBoundaryDensity β g Z -
      temporalBoundaryDensity β f Y * (∫ X, G X * q e X ∂ν)) /
        (temporalBoundaryDensity β f Y * temporalBoundaryDensity β g Z) =
      (∫ X, F X * q e X ∂ν) / temporalBoundaryDensity β f Y -
        (∫ X, G X * q e X ∂ν) / temporalBoundaryDensity β g Z
    field_simp
  unfold temporalMeanContact
  change (∫ p, F p.1 * G p.2 * (β * stripContact p.1 p.2 Y Z) ∂(ν.prod ν)) / _ = _
  simp_rw [point]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun e _ => term_i e), mul_div_assoc,
    Finset.sum_div]
  simp_rw [eval]

/-- The odds change bound needs only projected conditional means of
the seam action in the two orientations. -/
theorem temporal_boundary_prediction_change_of_means {β B : ℝ} (hβ : 0 ≤ β) (B0 : 0 ≤ B)
    {f g : Leaf SUtwo a n → ℝ} (hf : BM f) (hg : BM g)
    (f0 : ∀ X, 0 ≤ f X) (g0 : ∀ W, 0 ≤ g W) (Y Z : Leaf SUtwo a n)
    (mf : temporalMeanContact β f g Y Z ≤ B)
    (mr : temporalMeanContact β f g Z Y ≤ B)
    (hY : 0 < temporalBoundaryDensity β f Y + temporalBoundaryDensity β g Y)
    (hZ : 0 < temporalBoundaryDensity β f Z + temporalBoundaryDensity β g Z) :
    let P := fun U => wilsonSourcePrediction (temporalBoundaryDensity β f U)
      (temporalBoundaryDensity β g U)
    |P Z - P Y| ≤ ((Real.exp B - 1)/2) * (1 - (P Y)^2) := by
  have row (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    rw [temporal_row_ground_density]
    exact (temporal_kernel_bounds hβ).rowDensity_nonneg (temporal_kernel_ground hβ).weight X W
  have density (v : Leaf SUtwo a n → ℝ) (v0 : ∀ X, 0 ≤ v X) (U : Leaf SUtwo a n) :
      0 ≤ temporalBoundaryDensity β v U :=
    integral_nonneg fun X => mul_nonneg (v0 X) (row X U)
  obtain ⟨lo,hi⟩ := temporal_boundary_odds_mean_compare hβ hf hg f0 g0 Y Z mf mr
  rw [Real.exp_neg, ← div_eq_inv_mul] at lo
  have lo' := (div_le_iff₀ (Real.exp_pos B)).mp lo
  exact source_prediction_change_of_odds (density f f0 Y) (density g g0 Y)
    (density f f0 Z) (density g g0 Z) hY hZ (Real.one_le_exp B0) hi (by simpa [mul_comm] using lo')

end
end Foundations.Substitutions.WilsonTick

