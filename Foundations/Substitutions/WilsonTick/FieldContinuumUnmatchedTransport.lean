import Foundations.Substitutions.WilsonTick.FieldContinuumPhysicalOverlap

/-! Normalized residual transport for the actual Wilson row. Match the
common child first and carry only the two residual rows. Subsequent
cuts act on that surviving mass. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

def rowRemainder (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (x y z : X) : ℝ :=
  rowDensity μ k h x z - min (rowDensity μ k h x z) (rowDensity μ k h y z)

def residualWilsonPair (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (p q : X × X) : ℝ :=
  rowRemainder μ k h p.1 p.2 q.1 * rowRemainder μ k h p.2 p.1 q.2 /
    (1 - rowCommon μ k h p)

def residualWilsonStep (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (f : X × X → ℝ) (p : X × X) : ℝ :=
  ∫ q, residualWilsonPair μ k h p q * f q ∂(μ.prod μ)

private lemma row_remainder_bm (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (x y : X) : BM (rowRemainder μ k h x y) := by
  have a := hk.rowDensity_bm (μ := μ) hh.bm x
  have b := hk.rowDensity_bm (μ := μ) hh.bm y
  obtain ⟨C,hC⟩ := a.2
  have minBM : BM (fun z => min (rowDensity μ k h x z) (rowDensity μ k h y z)) :=
    ⟨a.1.min b.1,C,fun z => by
      rw [abs_of_nonneg (le_min (hk.rowDensity_nonneg hh _ _) (hk.rowDensity_nonneg hh _ _))]
      exact (min_le_left _ _).trans (abs_le.mp (hC z)).2⟩
  exact a.sub minBM

omit [Nonempty X] [IsProbabilityMeasure μ] in
private lemma row_remainder_nonneg (h : X → ℝ) (x y z : X) :
    0 ≤ rowRemainder μ k h x y z := sub_nonneg.mpr (min_le_left _ _)

theorem Bounds.row_remainder_mass (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (x y : X) :
    (∫ z, rowRemainder μ k h x y z ∂μ) = 1 - rowCommon μ k h (x,y) := by
  unfold rowRemainder rowCommon
  have a := (hk.rowDensity_bm (μ := μ) hh.bm x).int (μ := μ)
  have b := (hk.rowDensity_bm (μ := μ) hh.bm y).int (μ := μ)
  rw [integral_sub (f := rowDensity μ k h x)
    (g := fun z => min (rowDensity μ k h x z) (rowDensity μ k h y z))
    a (a.inf b),hk.rowDensity_one hh]

private lemma row_common_le_one (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p : X × X) : rowCommon μ k h p ≤ 1 := by
  rw [← sub_nonneg,← hk.row_remainder_mass (μ := μ) hh p.1 p.2]
  exact integral_nonneg (row_remainder_nonneg h _ _)

private lemma row_common_nonneg (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p : X × X) : 0 ≤ rowCommon μ k h p :=
  integral_nonneg fun _ => le_min (hk.rowDensity_nonneg hh _ _) (hk.rowDensity_nonneg hh _ _)

omit [Nonempty X] [IsProbabilityMeasure μ] in
private lemma row_common_swap (h : X → ℝ) (p : X × X) :
    rowCommon μ k h p.swap = rowCommon μ k h p := by
  unfold rowCommon
  simp only [Prod.fst_swap,Prod.snd_swap,min_comm]

private theorem residual_pair_bm_at (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p : X × X) : BM (residualWilsonPair μ k h p) := by
  let a := rowRemainder μ k h p.1 p.2
  let b := rowRemainder μ k h p.2 p.1
  have ab : BM (fun q : X × X => a q.1) := Replica.bm_comp (row_remainder_bm (μ := μ) hk hh _ _) measurable_fst
  have bb : BM (fun q : X × X => b q.2) := Replica.bm_comp (row_remainder_bm (μ := μ) hk hh _ _) measurable_snd
  have eq : residualWilsonPair μ k h p =
      fun q => a q.1 * b q.2 * (1 - rowCommon μ k h p)⁻¹ := by
    funext q
    exact div_eq_mul_inv _ _
  rw [eq]
  exact (ab.mul bb).mul (BM.const (1 - rowCommon μ k h p)⁻¹)

theorem Bounds.residual_pair_nonneg (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p q : X × X) : 0 ≤ residualWilsonPair μ k h p q := by
  unfold residualWilsonPair
  exact div_nonneg (mul_nonneg (row_remainder_nonneg h _ _ _) (row_remainder_nonneg h _ _ _))
    (sub_nonneg.mpr (row_common_le_one (μ := μ) hk hh p))

/-- Precisely one common-child mass is lost per cut. The zero-mass row
uses Lean's ordinary zero division and has no surviving pair. -/
theorem Bounds.residual_pair_mass (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p : X × X) :
    (∫ q, residualWilsonPair μ k h p q ∂(μ.prod μ)) = 1 - rowCommon μ k h p := by
  unfold residualWilsonPair
  rw [integral_div,integral_prod_mul,hk.row_remainder_mass (μ := μ) hh,hk.row_remainder_mass (μ := μ) hh]
  have swap : rowCommon μ k h (p.2,p.1) = rowCommon μ k h (p.1,p.2) :=
    row_common_swap h (p.1,p.2)
  rw [swap]
  by_cases eq : 1 - rowCommon μ k h p = 0
  · simp [eq]
  · exact mul_div_cancel_right₀ _ eq

private theorem residual_row_readout {h f : X → ℝ} (hk : Bounds k δ) (hh : Weight h)
    (hf : BM f) (p : X × X) :
    (∫ y, rowRemainder μ k h p.1 p.2 y * f y ∂μ) -
      (∫ y, rowRemainder μ k h p.2 p.1 y * f y ∂μ) =
      replicaDifference (ratio μ k h f) p := by
  let a := rowDensity μ k h p.1
  let b := rowDensity μ k h p.2
  let c := fun y => min (a y) (b y)
  have ha := (hk.rowDensity_bm (μ := μ) hh.bm p.1).int (μ := μ)
  have hb := (hk.rowDensity_bm (μ := μ) hh.bm p.2).int (μ := μ)
  have cf : Integrable (fun y => c y * f y) μ := by
    obtain ⟨C,hC⟩ := hf.2
    have hc : Integrable c μ := ha.inf hb
    refine Integrable.mono' (hc.norm.mul_const C)
      (hc.aestronglyMeasurable.mul hf.1.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul,Real.norm_eq_abs (f y)]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
  have fa := ((hk.rowDensity_bm (μ := μ) hh.bm p.1).mul hf).int (μ := μ)
  have fb := ((hk.rowDensity_bm (μ := μ) hh.bm p.2).mul hf).int (μ := μ)
  have A : (∫ y, rowRemainder μ k h p.1 p.2 y * f y ∂μ) =
      (∫ y, a y*f y ∂μ) - ∫ y, c y*f y ∂μ := by
    unfold rowRemainder
    simp_rw [sub_mul]
    exact integral_sub fa cf
  have B : (∫ y, rowRemainder μ k h p.2 p.1 y * f y ∂μ) =
      (∫ y, b y*f y ∂μ) - ∫ y, c y*f y ∂μ := by
    unfold rowRemainder
    simp_rw [min_comm (rowDensity μ k h p.2 _),sub_mul]
    exact integral_sub fb cf
  rw [A,B,sub_sub_sub_cancel_right]
  exact congrArg₂ (· - ·) (integral_rowDensity_mul h f p.1) (integral_rowDensity_mul h f p.2)

/-- Keeping the common child and deleting its signed distinction
commutes exactly with the physical transfer. -/
theorem Bounds.residual_step_intertwining (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (p : X × X) :
    residualWilsonStep μ k h (replicaDifference f) p =
      replicaDifference (ratio μ k h f) p := by
  let a := rowRemainder μ k h p.1 p.2
  let b := rowRemainder μ k h p.2 p.1
  let m := 1 - rowCommon μ k h p
  have ha := row_remainder_bm (μ := μ) hk hh p.1 p.2
  have hb := row_remainder_bm (μ := μ) hk hh p.2 p.1
  have am : ∫ y, a y ∂μ = m := hk.row_remainder_mass (μ := μ) hh p.1 p.2
  have bm : ∫ y, b y ∂μ = m := (hk.row_remainder_mass (μ := μ) hh p.2 p.1).trans
    (congrArg (1-·) (row_common_swap h (p.1,p.2)))
  have sig := residual_row_readout (μ := μ) hk hh hf p
  change (∫ y, a y*f y ∂μ) - (∫ y, b y*f y ∂μ) =
    replicaDifference (ratio μ k h f) p at sig
  by_cases zero : m = 0
  · have zeroInt (w : X → ℝ) (hW : BM w) (nn : ∀ y, 0 ≤ w y) (wm : ∫ y, w y ∂μ = 0) :
        ∫ y, w y*f y ∂μ = 0 := by
      obtain ⟨C,hC⟩ := hf.2
      have hf0 := (hW.mul hf).int (μ := μ)
      have upper : (∫ y, |w y*f y| ∂μ) ≤ 0 := by
        have H := integral_mono hf0.norm (hW.int.mul_const C) fun y => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn y)]
          exact mul_le_mul_of_nonneg_left (hC y) (nn y)
        rwa [integral_mul_const,wm,zero_mul] at H
      have hh := (abs_le.mp ((abs_integral_le_integral_abs).trans upper))
      linarith only [hh.1,hh.2]
    have A := zeroInt a ha (row_remainder_nonneg h _ _) (am.trans zero)
    have B := zeroInt b hb (row_remainder_nonneg h _ _) (bm.trans zero)
    have rhs : replicaDifference (ratio μ k h f) p = 0 := by linarith only [sig,A,B]
    unfold residualWilsonStep residualWilsonPair
    change (∫ q, (a q.1*b q.2/m) * replicaDifference f q ∂(μ.prod μ)) = _
    simp [zero,rhs]
  · unfold residualWilsonStep residualWilsonPair
    change (∫ q, (a q.1*b q.2/m) * (f q.1-f q.2) ∂(μ.prod μ)) = _
    have E (q : X × X) : (a q.1*b q.2/m) * (f q.1-f q.2) =
        ((a q.1*f q.1)*b q.2 - a q.1*(b q.2*f q.2))/m := by ring
    simp_rw [E]
    rw [integral_div,integral_sub (f := fun q : X × X => (a q.1*f q.1)*b q.2)
      (g := fun q : X × X => a q.1*(b q.2*f q.2))
        (((ha.mul hf).int (μ := μ)).mul_prod hb.int)
        (ha.int.mul_prod ((hb.mul hf).int (μ := μ))),
      integral_prod_mul (fun y => a y*f y) b,integral_prod_mul a (fun y => b y*f y),am,bm]
    rw [mul_comm m,← sub_mul,mul_div_cancel_right₀ _ zero,sig]


theorem Ground.residual_pair_measurable (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) :
    Measurable (fun z : (X × X) × (X × X) => residualWilsonPair μ k h z.1 z.2) := by
  let w := rowDensity μ k h
  have wr : Measurable (fun q : X × X => w q.1 q.2) := (ground.row_joint_bm hk).1
  let W := (X × X) × (X × X)
  have read (f g : X × X → X) (hf : Measurable f) (hg : Measurable g) :
      Measurable (fun z : W => w (f z.1) (g z.2)) :=
    wr.comp ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd))
  have a := read Prod.fst Prod.fst measurable_fst measurable_fst
  have b := read Prod.snd Prod.fst measurable_snd measurable_fst
  have c := read Prod.snd Prod.snd measurable_snd measurable_snd
  have d := read Prod.fst Prod.snd measurable_fst measurable_snd
  have mass := (ground.row_common_bm hk).1.comp (measurable_fst : Measurable (Prod.fst : W → X × X))
  exact ((a.sub (a.min b)).mul (c.sub (c.min d))).div (measurable_const.sub mass)

private theorem residual_step_integrable (hk : Bounds k δ) {h : X → ℝ}
    (hh : Weight h) {f : X × X → ℝ} (hf : BM f) (p : X × X) :
    Integrable (fun q => residualWilsonPair μ k h p q * f q) (μ.prod μ) :=
  ((residual_pair_bm_at (μ := μ) hk hh p).mul hf).int

theorem Bounds.residual_step_mono (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    {f g : X × X → ℝ} (hf : BM f) (hg : BM g) (le : ∀ p, f p ≤ g p) (p : X × X) :
    residualWilsonStep μ k h f p ≤ residualWilsonStep μ k h g p :=
  integral_mono (residual_step_integrable (μ := μ) hk hh hf p) (residual_step_integrable (μ := μ) hk hh hg p)
    (fun q => mul_le_mul_of_nonneg_left (le q) (hk.residual_pair_nonneg (μ := μ) hh p q))

omit [Nonempty X] [IsProbabilityMeasure μ] in
private theorem residual_step_const_mul {h : X → ℝ}
    (f : X × X → ℝ) (c : ℝ) (p : X × X) :
    residualWilsonStep μ k h (fun q => c*f q) p = c * residualWilsonStep μ k h f p := by
  unfold residualWilsonStep
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun q => by ring)

theorem Ground.residual_step_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {f : X × X → ℝ} (hf : BM f) :
    BM (residualWilsonStep μ k h f) := by
  let Q := fun q : (X × X) × (X × X) => residualWilsonPair μ k h q.1 q.2 * f q.2
  have mq : Measurable Q :=
    (ground.residual_pair_measurable hk).mul (hf.1.comp measurable_snd)
  obtain ⟨C,hC⟩ := hf.2
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC (Classical.choice inferInstance,Classical.choice inferInstance))
  refine ⟨mq.stronglyMeasurable.integral_prod_right'.measurable,C,fun p => ?_⟩
  have I := residual_step_integrable (μ := μ) hk ground.weight hf p
  have IK := (residual_pair_bm_at (μ := μ) hk ground.weight p).int (μ := μ.prod μ)
  have int := integral_mono I.norm (IK.mul_const C) (fun q => by
    rw [norm_mul,Real.norm_eq_abs (f q),Real.norm_eq_abs,abs_of_nonneg
      (hk.residual_pair_nonneg (μ := μ) ground.weight p q)]
    exact mul_le_mul_of_nonneg_left (hC q) (hk.residual_pair_nonneg (μ := μ) ground.weight p q))
  rw [integral_mul_const,hk.residual_pair_mass (μ := μ) ground.weight] at int
  exact (abs_integral_le_integral_abs.trans int).trans
    (mul_le_of_le_one_left C0 (sub_le_self _ (row_common_nonneg (μ := μ) hk ground.weight p)))

def residualWilsonSurvival (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ) (j : ℕ) :
    X × X → ℝ :=
  (residualWilsonStep μ k h)^[j] (fun _ => 1)

theorem Ground.residual_survival_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (j : ℕ) : BM (residualWilsonSurvival μ k h j) := by
  induction j with
  | zero => exact BM.const 1
  | succ j ih =>
    unfold residualWilsonSurvival
    rw [Function.iterate_succ_apply']
    exact ground.residual_step_bm hk ih

theorem Ground.residual_survival_decreasing (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (p : X × X) :
    Antitone (fun j => residualWilsonSurvival μ k h j p) := by
  apply antitone_nat_of_succ_le
  intro j
  induction j generalizing p with
  | zero =>
    change (∫ q, residualWilsonPair μ k h p q * 1 ∂(μ.prod μ)) ≤ 1
    simp only [mul_one]
    rw [hk.residual_pair_mass (μ := μ) ground.weight]
    exact sub_le_self _ (row_common_nonneg (μ := μ) hk ground.weight p)
  | succ j ih =>
    simp only [residualWilsonSurvival,Function.iterate_succ_apply' (n := j+1),
      Function.iterate_succ_apply' (n := j)]
    simpa only [residualWilsonSurvival,Function.iterate_succ_apply' (n := j)] using
      hk.residual_step_mono (μ := μ) ground.weight
        (ground.residual_survival_bm hk (j+1)) (ground.residual_survival_bm hk j) ih p

/-- A match on any earlier cut of a block is already counted at the
end of the block. The common mass is never fed back into the survivor. -/
theorem Ground.residual_block_drop (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (K : ℕ) {q : ℝ} (q0 : 0 ≤ q)
    (cover : ∀ p : X × X, ∃ j ≤ K, residualWilsonSurvival μ k h j p ≤ q)
    (j : ℕ) (p : X × X) : residualWilsonSurvival μ k h (j*K) p ≤ q^j := by
  let T := residualWilsonStep μ k h
  have bound (p : X × X) : residualWilsonSurvival μ k h K p ≤ q := by
    obtain ⟨d,hd,loss⟩ := cover p
    exact (ground.residual_survival_decreasing hk p hd).trans loss
  have constBound (v : ℝ) (N : ℕ)
      (f : X × X → ℝ) (hf : BM f) (le : ∀ p, f p ≤ v) (p : X × X) :
      (T^[N]) f p ≤ v * residualWilsonSurvival μ k h N p := by
    have bm (j : ℕ) : BM ((T^[j]) f) := by
      induction j with
      | zero => exact hf
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ground.residual_step_bm hk ih
    induction N generalizing p with
    | zero => simpa [residualWilsonSurvival] using le p
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      change T ((T^[N]) f) p ≤ v * residualWilsonSurvival μ k h (N+1) p
      calc
        _ ≤ T (fun y => v*residualWilsonSurvival μ k h N y) p :=
          hk.residual_step_mono (μ := μ) ground.weight (bm N)
            ((BM.const v).mul (ground.residual_survival_bm hk N)) ih p
        _ = _ := by
          unfold residualWilsonSurvival
          rw [Function.iterate_succ_apply' (n := N)]
          exact residual_step_const_mul _ _ _
  induction j generalizing p with
  | zero => simp [residualWilsonSurvival]
  | succ j ih =>
    rw [Nat.succ_mul]
    have e : residualWilsonSurvival μ k h (j*K+K) p =
        (T^[K]) (residualWilsonSurvival μ k h (j*K)) p := by
      unfold residualWilsonSurvival
      rw [Nat.add_comm,Function.iterate_add_apply]
    rw [e]
    focus
      calc
        _ ≤ q^j * residualWilsonSurvival μ k h K p :=
          constBound (q^j) K _ (ground.residual_survival_bm hk _) ih p
        _ ≤ q^(j+1) := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left (bound p) (pow_nonneg q0 _)


private theorem residual_step_sub (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    {f g : X × X → ℝ} (hf : BM f) (hg : BM g) :
    residualWilsonStep μ k h (fun q => f q - g q) =
      fun p => residualWilsonStep μ k h f p - residualWilsonStep μ k h g p := by
  funext p
  unfold residualWilsonStep
  simp_rw [mul_sub]
  exact integral_sub (residual_step_integrable (μ := μ) hk hh hf p)
    (residual_step_integrable (μ := μ) hk hh hg p)

private theorem Ground.residual_iter_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (j : ℕ) {f : X × X → ℝ} (hf : BM f) :
    BM ((residualWilsonStep μ k h)^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ground.residual_step_bm hk ih

/-- At each cut the first-exit mass is exactly the surviving mass
entering that cut composed with its common-child row. -/
theorem Ground.residual_first_exit (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (j : ℕ) (p : X × X) :
    residualWilsonSurvival μ k h j p - residualWilsonSurvival μ k h (j+1) p =
      ((residualWilsonStep μ k h)^[j]) (rowCommon μ k h) p := by
  let T := residualWilsonStep μ k h
  induction j generalizing p with
  | zero =>
    change 1 - (∫ q, residualWilsonPair μ k h p q * 1 ∂(μ.prod μ)) = rowCommon μ k h p
    simp only [mul_one]
    rw [hk.residual_pair_mass (μ := μ) ground.weight,sub_sub_cancel]
  | succ j ih =>
    have e : (fun p => residualWilsonSurvival μ k h j p -
      residualWilsonSurvival μ k h (j+1) p) = (T^[j]) (rowCommon μ k h) := funext ih
    have step := residual_step_sub (μ := μ) hk ground.weight (ground.residual_survival_bm hk j)
      (ground.residual_survival_bm hk (j+1))
    have applied := congrFun step p
    rw [e] at applied
    simpa only [residualWilsonSurvival,Function.iterate_succ_apply' (n := j+1),
      Function.iterate_succ_apply' (n := j)] using applied.symm

/-- The surviving and first-matched parts sum to the original unit
mass, without charging any matched mass twice. -/
theorem Ground.residual_mass_partition (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (j : ℕ) (p : X × X) :
    residualWilsonSurvival μ k h j p +
      ∑ i ∈ Finset.range j, ((residualWilsonStep μ k h)^[i]) (rowCommon μ k h) p = 1 := by
  induction j with
  | zero => simp [residualWilsonSurvival]
  | succ j ih =>
    rw [Finset.sum_range_succ,← ground.residual_first_exit hk j p]
    linarith only [ih]

private theorem Bounds.residual_iter_intertwining (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (j : ℕ) :
    (residualWilsonStep μ k h)^[j] (replicaDifference f) =
      replicaDifference ((ratio μ k h)^[j] f) := by
  have bm (j : ℕ) : BM (((ratio μ k h)^[j]) f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh ih
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact funext (hk.residual_step_intertwining hh (bm j))

/-- At any cut the genuine physical readout discrepancy is paid only
by the surviving histories. -/
theorem Ground.physical_discrepancy_le_survival (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (hf : BM f) {C : ℝ}
    (bounded : ∀ p, |replicaDifference f p| ≤ C) (j : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[j] f) p| ≤ C * residualWilsonSurvival μ k h j p := by
  rw [← hk.residual_iter_intertwining ground.weight hf]
  let T := residualWilsonStep μ k h
  have read : BM (replicaDifference f) := (Replica.bm_comp hf measurable_fst).sub
    (Replica.bm_comp hf measurable_snd)
  induction j generalizing p with
  | zero => simpa [residualWilsonSurvival] using bounded p
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let g := (T^[j]) (replicaDifference f)
    have bm := ground.residual_iter_bm hk j read
    have i := residual_step_integrable (μ := μ) hk ground.weight bm p
    have i' := residual_step_integrable (μ := μ) hk ground.weight
      ((BM.const C).mul (ground.residual_survival_bm hk j)) p
    calc
      _ ≤ ∫ y, |residualWilsonPair μ k h p y * g y| ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ ≤ ∫ y, residualWilsonPair μ k h p y * (C * residualWilsonSurvival μ k h j y)
          ∂(μ.prod μ) := by
        apply integral_mono i.norm i'
        intro y
        change |residualWilsonPair μ k h p y * g y| ≤ _
        rw [abs_mul,abs_of_nonneg (hk.residual_pair_nonneg ground.weight p y)]
        exact mul_le_mul_of_nonneg_left (ih y) (hk.residual_pair_nonneg ground.weight p y)
      _ = _ := by
        unfold residualWilsonSurvival
        rw [Function.iterate_succ_apply' (n := j)]
        exact residual_step_const_mul _ _ _


/-- The Pisot coverage step in first-exit mass units. A different
early cut may supply the loss for each parent pair. -/
theorem Ground.physical_discrepancy_from_match_soon (hk : Bounds k δ)
    {l : ℝ} {h f : X → ℝ} (ground : Ground μ k l h)
    (hf : BM f) {C : ℝ} (C0 : 0 ≤ C) (osc : ∀ p, |replicaDifference f p| ≤ C)
    (K : ℕ) {α : ℝ} (α1 : α ≤ 1)
    (covered : ∀ p : X × X, ∃ d ≤ K,
      α ≤ ∑ i ∈ Finset.range d, ((residualWilsonStep μ k h)^[i]) (rowCommon μ k h) p)
    (j : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[j*K] f) p| ≤ C*(1-α)^j := by
  have h (p : X × X) : ∃ d ≤ K, residualWilsonSurvival μ k h d p ≤ 1-α := by
    obtain ⟨d,hd,loss⟩ := covered p
    exact ⟨d,hd,by linarith only [ground.residual_mass_partition hk d p,loss]⟩
  exact (ground.physical_discrepancy_le_survival hk hf osc (j*K) p).trans
    (mul_le_mul_of_nonneg_left (ground.residual_block_drop hk K (sub_nonneg.mpr α1) h j p) C0)

/-- Under the original vacuum law the squared readout discrepancy
loses the same matched mass. This uses reversibility of the physical
transfer and no reversibility assumption on the residual coupling. -/
theorem Ground.even_correlation_from_match_soon (hk : Bounds k δ)
    {l : ℝ} {h f : X → ℝ} (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (hf : BM f) (centered : vac μ h f = 0) {C : ℝ} (C0 : 0 ≤ C)
    (osc : ∀ p, |replicaDifference f p| ≤ C)
    (K : ℕ) {α : ℝ} (α1 : α ≤ 1)
    (covered : ∀ p : X × X, ∃ d ≤ K,
      α ≤ ∑ i ∈ Finset.range d, ((residualWilsonStep μ k h)^[i]) (rowCommon μ k h) p)
    (j : ℕ) :
    vac μ h (fun x => f x * ((ratio μ k h)^[2*(j*K)]) f x) ≤ C^2/2 * ((1-α)^j)^2 := by
  let P := ratio μ k h
  let g := (P^[j*K]) f
  let z := ∫ x, h x ^ 2 ∂μ
  have bm (i : ℕ) : BM ((P^[i]) f) := by
    induction i with
    | zero => exact hf
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm ground.weight ih
  have mean (i : ℕ) : vac μ h ((P^[i]) f) = 0 := by
    induction i with
    | zero => exact centered
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      unfold vac at ih ⊢
      rw [ground.stationary hk symm (bm i)]
      exact ih
  have gd : BM (replicaDifference g) :=
    (Replica.bm_comp (bm _) measurable_fst).sub (Replica.bm_comp (bm _) measurable_snd)
  let W := fun p : X × X => h p.1 ^ 2 * h p.2 ^ 2
  have wb : BM W := (Replica.bm_comp ground.sq_bm measurable_fst).mul
    (Replica.bm_comp ground.sq_bm measurable_snd)
  have fin : Integrable (fun p => W p * replicaDifference g p ^ 2) (μ.prod μ) := by
    simpa only [pow_two] using (wb.mul (gd.mul gd)).int (μ := μ.prod μ)
  let A := C*(1-α)^j
  have pp (p : X × X) : replicaDifference g p ^ 2 ≤ A^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (ground.physical_discrepancy_from_match_soon hk hf C0 osc K α1 covered j p) 2
  have upper := integral_mono fin (wb.int.mul_const (μ := μ.prod μ) (A^2))
    (fun p => mul_le_mul_of_nonneg_left (pp p) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [integral_mul_const] at upper
  change (∫ p, (h p.1 ^ 2 * h p.2 ^ 2) * replicaDifference g p ^ 2 ∂(μ.prod μ)) ≤
    (∫ p, h p.1 ^ 2*h p.2 ^ 2 ∂(μ.prod μ)) * A^2 at upper
  rw [ground.pair_difference_sq (bm (j*K)) (mean (j*K)),
    integral_prod_mul (fun x => h x^2) (fun x => h x^2)] at upper
  rw [ground.vacuum_even_moment hk symm hf (j*K)]
  have z0 : 0 < z := ground.sq_int_pos
  unfold vac
  change (∫ x, h x^2 * (g x * g x) ∂μ) / z ≤ _
  have outer : (2*z) * (∫ x, h x^2*(g x*g x) ∂μ) ≤
      (2*z) * (z * (C^2/2 * ((1-α)^j)^2)) := by
    simp only [← pow_two] 
    exact upper.trans_eq (by unfold A; ring)
  apply (div_le_iff₀ z0).mpr
  exact (le_of_mul_le_mul_left outer (mul_pos (by norm_num) z0)).trans_eq (mul_comm _ _)


open Classical in
/-- First entrance of a surviving pair into a set of matched types.
At the first entrance the history is counted and stopped. -/
def residualFirstEntrance (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (S : Set (X × X)) : ℕ → (X × X → ℝ)
  | 0, _ => 0
  | j+1, p => if p ∈ S then 1 else residualWilsonStep μ k h (residualFirstEntrance μ k h S j) p

private theorem Ground.residual_first_entrance_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {S : Set (X × X)} (hS : MeasurableSet S) (j : ℕ) :
    BM (residualFirstEntrance μ k h S j) := by
  classical
  induction j with
  | zero => exact BM.const 0
  | succ j ih =>
    let g := residualWilsonStep μ k h (residualFirstEntrance μ k h S j)
    have hg : BM g := G.residual_step_bm hk ih
    obtain ⟨M,hM⟩ := hg.2
    refine ⟨measurable_const.piecewise hS hg.1,max 1 M,?_⟩
    intro p
    change |if p ∈ S then (1 : ℝ) else g p| ≤ max 1 M
    by_cases mem : p ∈ S
    · simp [mem]
    · rw [if_neg mem]
      exact (hM p).trans (le_max_right _ _)

/-- Entry into a geometric matching region charges a definite part
of the incoming mass. Earlier matches are already subtracted from
survival, so the estimate does not require independent trials. -/
theorem Ground.residual_loss_from_first_entrance (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (G : Ground μ k l h) {S : Set (X × X)} (hS : MeasurableSet S)
    {α : ℝ} (match_mass : ∀ p ∈ S, α ≤ rowCommon μ k h p)
    (j : ℕ) (p : X × X) :
    α * residualFirstEntrance μ k h S j p ≤ 1 - residualWilsonSurvival μ k h j p := by
  classical
  let T := residualWilsonStep μ k h
  induction j generalizing p with
  | zero => simp [residualFirstEntrance,residualWilsonSurvival]
  | succ j ih =>
    have survival : residualWilsonSurvival μ k h (j+1) p = T (residualWilsonSurvival μ k h j) p := by
      unfold residualWilsonSurvival
      rw [Function.iterate_succ_apply']
    have row : T (fun _ => 1) p = 1 - rowCommon μ k h p := by
      unfold T residualWilsonStep
      simp only [mul_one]
      exact hk.residual_pair_mass (μ := μ) G.weight p
    have hs := residual_step_sub (μ := μ) hk G.weight (BM.const 1)
      (G.residual_survival_bm hk j)
    have step := congrFun hs p
    change T (fun p => 1-residualWilsonSurvival μ k h j p) p =
      T (fun _ => 1) p - T (residualWilsonSurvival μ k h j) p at step
    rw [row,← survival] at step
    have positive : 0 ≤ T (fun p => 1-residualWilsonSurvival μ k h j p) p :=
      integral_nonneg fun q => mul_nonneg (hk.residual_pair_nonneg (μ := μ) G.weight p q)
        (sub_nonneg.mpr (G.residual_survival_decreasing hk q (Nat.zero_le j)))
    by_cases inside : p ∈ S
    · simp only [residualFirstEntrance,if_pos inside,mul_one]
      linarith only [match_mass p inside,step,positive]
    · simp only [residualFirstEntrance,if_neg inside]
      have ib := G.residual_first_entrance_bm hk hS j
      have c0 := row_common_nonneg (μ := μ) hk G.weight p
      calc
        _ = T (fun q => α * residualFirstEntrance μ k h S j q) p :=
          (residual_step_const_mul _ _ _).symm
        _ ≤ T (fun q => 1-residualWilsonSurvival μ k h j q) p :=
          hk.residual_step_mono (μ := μ) G.weight ((BM.const α).mul ib)
            ((BM.const 1).sub (G.residual_survival_bm hk j)) ih p
        _ ≤ _ := by linarith only [step,c0]

end

end Foundations.Substitutions.WilsonTick.Doeblin
