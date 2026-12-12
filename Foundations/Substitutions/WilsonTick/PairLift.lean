import Foundations.Substitutions.WilsonTick.CarrierProbe

/-! An exact interpretation of the physical transfer as transport of
unmatched paired distinctions. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

/-- The symmetric part of the direct and crossed pair weights can be
deleted on signed differences. The leftover is a positive kernel. -/
def unmatchedPair (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ) (p q : X × X) : ℝ :=
  let direct := rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2
  let cross := rowDensity μ k h p.1 q.2 * rowDensity μ k h p.2 q.1
  direct - min direct cross

def pairStep (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (F : X × X → ℝ) (p : X × X) : ℝ :=
  ∫ q, unmatchedPair μ k h p q * F q ∂(μ.prod μ)

omit [Nonempty X] [IsProbabilityMeasure μ] in
theorem unmatched_pair_nonneg (h : X → ℝ) (p q : X × X) :
    0 ≤ unmatchedPair μ k h p q := sub_nonneg.mpr (min_le_left _ _)

theorem unmatched_pair_le (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    (p q : X × X) :
    unmatchedPair μ k h p q ≤ rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2 := by
  unfold unmatchedPair
  exact sub_le_self _ (le_min
    (mul_nonneg (hk.rowDensity_nonneg hh _ _) (hk.rowDensity_nonneg hh _ _))
    (mul_nonneg (hk.rowDensity_nonneg hh _ _) (hk.rowDensity_nonneg hh _ _)))

/-- A positive pair transfer that preserves detailed balance with respect
to two independent vacuum slices. -/
theorem Ground.pair_balance {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (p q : X × X) :
    (h p.1 ^ 2 * h p.2 ^ 2) * unmatchedPair μ k h p q =
    (h q.1 ^ 2 * h q.2 ^ 2) * unmatchedPair μ k h q p := by
  let w := rowDensity μ k h
  have same (x y z t : X) :
      (h x ^ 2 * h y ^ 2) * (w x z * w y t) =
      (h z ^ 2 * h t ^ 2) * (w z x * w t y) := by
    calc
      _ = (h x ^ 2 * w x z) * (h y ^ 2 * w y t) := by ring
      _ = _ := by rw [ground.row_balance symm x z, ground.row_balance symm y t]; ring
  have h₀ (x y : X) : 0 ≤ h x ^ 2 * h y ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  change _ * (w p.1 q.1 * w p.2 q.2 - min (w p.1 q.1 * w p.2 q.2) (w p.1 q.2 * w p.2 q.1)) =
    _ * (w q.1 p.1 * w q.2 p.2 - min (w q.1 p.1 * w q.2 p.2) (w q.1 p.2 * w q.2 p.1))
  simp only [mul_sub, mul_min_of_nonneg _ _ (h₀ _ _)]
  rw [same p.1 p.2 q.1 q.2, same p.1 p.2 q.2 q.1, mul_comm (h q.2 ^ 2) (h q.1 ^ 2),
    mul_comm (w q.2 p.1) (w q.1 p.2)]

/-- The common part of the two assignments cancels before the
physical difference is transferred. This intertwines the real
Wilson ground-state transform with the unmatched pair dynamics. -/
theorem Bounds.pair_intertwining (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (p : X × X) :
    pairStep μ k h (replicaDifference f) p =
      replicaDifference (ratio μ k h f) p := by
  let a := rowDensity μ k h p.1
  let b := rowDensity μ k h p.2
  let D := fun q : X × X => a q.1 * b q.2
  let C := fun q : X × X => min (D q) (D q.swap)
  let F := fun q : X × X => f q.1 - f q.2
  have ha := hk.rowDensity_bm (μ := μ) hh.bm p.1
  have hb := hk.rowDensity_bm (μ := μ) hh.bm p.2
  have d : BM D := (Replica.bm_comp ha measurable_fst).mul (Replica.bm_comp hb measurable_snd)
  have cd : BM (fun q : X × X => D q.swap) := Replica.bm_comp d measurable_swap
  have hC : Integrable C (μ.prod μ) := d.int.inf cd.int
  have hF : BM F := (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  obtain ⟨M, hM⟩ := hF.2
  have cF : Integrable (fun q => C q * F q) (μ.prod μ) := by
    apply Integrable.mono' (hC.norm.mul_const M) (hC.aestronglyMeasurable.mul hF.1.aestronglyMeasurable)
    exact Eventually.of_forall fun q => by
      change ‖C q * F q‖ ≤ ‖C q‖ * M
      rw [norm_mul, Real.norm_eq_abs (F q)]
      exact mul_le_mul_of_nonneg_left (hM q) (norm_nonneg _)
  have cSwap : (∫ q, C q * F q ∂(μ.prod μ)) = 0 := by
    have e (q : X × X) : C q.swap * F q.swap = -(C q * F q) := by
      have h : C q.swap = C q := by simp only [C, Prod.swap_swap, min_comm]
      rw [h]
      unfold F
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have law := integral_prod_swap (fun q => C q * F q) (μ := μ) (ν := μ)
    change ∫ q, C q.swap * F q.swap ∂(μ.prod μ) = ∫ q, C q * F q ∂(μ.prod μ) at law
    simp_rw [e, integral_neg] at law
    linarith only [law]
  have dF := (d.mul hF).int (μ := μ.prod μ)
  change (∫ q, (D q - C q) * F q ∂(μ.prod μ)) = _
  simp_rw [sub_mul]
  rw [integral_sub dF cF, cSwap, sub_zero]
  have h₁ : Integrable (fun q : X × X => (a q.1 * f q.1) * b q.2) (μ.prod μ) :=
    (ha.mul hf).int.mul_prod hb.int
  have h₂ : Integrable (fun q : X × X => a q.1 * (b q.2 * f q.2)) (μ.prod μ) :=
    ha.int.mul_prod (hb.mul hf).int
  have lin (q : X × X) : D q * F q =
      (a q.1 * f q.1) * b q.2 - a q.1 * (b q.2 * f q.2) := by unfold D F; ring
  simp_rw [lin]
  rw [integral_sub h₁ h₂, integral_prod_mul (fun x => a x * f x) b,
    integral_prod_mul a (fun x => b x * f x),
    show (∫ y, a y ∂μ) = 1 from hk.rowDensity_one hh p.1,
    show (∫ y, b y ∂μ) = 1 from hk.rowDensity_one hh p.2, mul_one, one_mul]
  exact congrArg₂ (· - ·) (integral_rowDensity_mul h f p.1) (integral_rowDensity_mul h f p.2)

/-- The comparison keeps every centered distinction. This is the
normalization for the physical product of two independent vacuum
draws, before dividing by the square of the vacuum normalizer. -/
theorem Ground.pair_difference_sq {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (hf : BM f)
    (centered : vac μ h f = 0) :
    (∫ q : X × X, (h q.1 ^ 2 * h q.2 ^ 2) * replicaDifference f q ^ 2 ∂(μ.prod μ)) =
      2 * (∫ x, h x ^ 2 ∂μ) * (∫ x, h x ^ 2 * f x ^ 2 ∂μ) := by
  let H := fun x => h x ^ 2
  let B := fun x => h x ^ 2 * f x
  let A := fun x => h x ^ 2 * f x ^ 2
  have hH : BM H := ground.sq_bm
  have hB : BM B := hH.mul hf
  have hA : BM A := by
    change BM (fun x => H x * f x ^ 2)
    simpa only [pow_two] using hH.mul (hf.mul hf)
  have z : (∫ x, B x ∂μ) = 0 := by
    change (∫ x, B x ∂μ) / (∫ x, H x ∂μ) = 0 at centered
    exact (div_eq_zero_iff.mp centered).resolve_right ground.sq_int_pos.ne'
  have term (q : X × X) :
      (h q.1 ^ 2 * h q.2 ^ 2) * replicaDifference f q ^ 2 =
        (A q.1 * H q.2 + H q.1 * A q.2) - 2 * (B q.1 * B q.2) := by
    change _ * (f q.1 - f q.2) ^ 2 = _
    unfold A H B
    ring
  simp_rw [term]
  rw [integral_sub (f := fun q : X × X => A q.1 * H q.2 + H q.1 * A q.2)
      (g := fun q : X × X => 2 * (B q.1 * B q.2))
      ((hA.int.mul_prod hH.int).add (hH.int.mul_prod hA.int))
      ((hB.int.mul_prod hB.int).const_mul _),
    integral_add (hA.int.mul_prod hH.int) (hH.int.mul_prod hA.int),
    integral_const_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul, z]
  change _ = 2 * (∫ x, H x ∂μ) * (∫ x, A x ∂μ)
  ring

/-- Averaging out the second independent vacuum coordinate recovers
the entire original centered readout from the comparison. -/
theorem Ground.pair_readback {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (hf : BM f) (x : X) :
    vac μ h (fun y => replicaDifference f (x,y)) = f x - vac μ h f := by
  have hi : Integrable (fun y => h y ^ 2 * f y) μ := (ground.sq_bm.mul hf).int
  unfold vac
  have eq (y : X) : h y ^ 2 * replicaDifference f (x,y) =
      f x * h y ^ 2 - h y ^ 2 * f y := by
    change h y ^ 2 * (f x - f y) = _
    ring
  simp_rw [eq]
  rw [integral_sub (f := fun y => f x * h y ^ 2) (g := fun y => h y ^ 2 * f y)
      (ground.sq_bm.int.const_mul _) hi, integral_const_mul, sub_div,
    mul_div_cancel_right₀ _ ground.sq_int_pos.ne']

/-- Measurability and boundedness of the actual surviving pair kernel. -/
theorem Ground.unmatched_pair_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) :
    BM (fun z : (X × X) × (X × X) => unmatchedPair μ k h z.1 z.2) := by
  let w := rowDensity μ k h
  let direct := fun z : (X × X) × (X × X) => w z.1.1 z.2.1 * w z.1.2 z.2.2
  let cross := fun z : (X × X) × (X × X) => w z.1.1 z.2.2 * w z.1.2 z.2.1
  have row := ground.row_joint_bm hk
  have term (r s : X × X → X) (hr : Measurable r) (hs : Measurable s) :
      BM (fun z : (X × X) × (X × X) => w (r z.1) (s z.2)) :=
    Replica.bm_comp row ((hr.comp measurable_fst).prodMk (hs.comp measurable_snd))
  have dir : BM direct := (term _ _ measurable_fst measurable_fst).mul
    (term _ _ measurable_snd measurable_snd)
  have cr : BM cross := (term _ _ measurable_fst measurable_snd).mul
    (term _ _ measurable_snd measurable_fst)
  obtain ⟨C, hC⟩ := dir.2
  refine ⟨dir.1.sub (dir.1.min cr.1), C, fun z => ?_⟩
  change |unmatchedPair μ k h z.1 z.2| ≤ C
  rw [abs_of_nonneg (unmatched_pair_nonneg h z.1 z.2)]
  exact (unmatched_pair_le hk ground.weight z.1 z.2).trans ((le_abs_self _).trans (hC z))

theorem Ground.pairStep_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {F : X × X → ℝ} (hF : BM F) :
    BM (pairStep μ k h F) := by
  let Q := fun z : (X × X) × (X × X) => unmatchedPair μ k h z.1 z.2 * F z.2
  have hQ : BM Q := (ground.unmatched_pair_bm hk).mul (Replica.bm_comp hF measurable_snd)
  obtain ⟨C, hC⟩ := hQ.2
  refine ⟨hQ.1.stronglyMeasurable.integral_prod_right'.measurable, C, fun p => ?_⟩
  change |∫ q, Q (p,q) ∂(μ.prod μ)| ≤ C
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ.prod μ) (f := fun q => Q (p,q)) (C := C)
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hC (p,q))

/-- The geometric proof can be interpreted at once, through any number
of cuts, without tracking arbitrary Wilson test functions step by step. -/
theorem Bounds.pair_iter_intertwining (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (N : ℕ) :
    (pairStep μ k h)^[N] (replicaDifference f) =
      replicaDifference ((ratio μ k h)^[N] f) := by
  have bm (j : ℕ) : BM ((ratio μ k h)^[j] f) := by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm hh ih
  induction N with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext p
    exact hk.pair_intertwining hh (bm j) p

/-- Survival of the full unmatched carrier bounds every transported
distinction at once. This compares against the positive unit readout. -/
theorem Ground.distinction_le_survival (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (hf : BM f) {C : ℝ} (cap : ∀ x, |f x| ≤ C)
    (N : ℕ) (p : X × X) :
    |replicaDifference ((ratio μ k h)^[N] f) p| ≤
      (2 * C) * ((pairStep μ k h)^[N] (fun _ => 1) p) := by
  rw [← hk.pair_iter_intertwining ground.weight hf]
  let T := pairStep μ k h
  let d := replicaDifference f
  have bd : BM d := (Replica.bm_comp hf measurable_fst).sub (Replica.bm_comp hf measurable_snd)
  have bm (F : X × X → ℝ) (hF : BM F) (j : ℕ) : BM ((T^[j]) F) := by
    induction j with
    | zero => exact hF
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ground.pairStep_bm hk ih
  change |(T^[N]) d p| ≤ _
  induction N generalizing p with
  | zero =>
    change |f p.1 - f p.2| ≤ (2 * C) * 1
    exact (abs_sub _ _).trans (by linarith only [cap p.1, cap p.2])
  | succ j ih =>
    let A := (T^[j]) d
    let V : X × X → ℝ := (T^[j]) (fun _ => 1)
    let W := unmatchedPair μ k h p
    have wi : BM W :=
      Replica.bm_comp (ground.unmatched_pair_bm hk) (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun q => |W q * A q|) (μ.prod μ) := ((wi.mul (bm d bd j)).int).abs
    have hj : Integrable (fun q => (2 * C) * (W q * V q)) (μ.prod μ) :=
      ((wi.mul (bm _ (BM.const 1) j)).int).const_mul _
    change |(T^[j+1]) d p| ≤ (2 * C) * (T^[j+1]) (fun _ => 1) p
    simp only [Function.iterate_succ_apply']
    change |∫ q, W q * A q ∂(μ.prod μ)| ≤ (2 * C) * ∫ q, W q * V q ∂(μ.prod μ)
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono hi hj
    intro q
    change |W q * A q| ≤ (2 * C) * (W q * V q)
    rw [abs_mul, abs_of_nonneg (unmatched_pair_nonneg h p q)]
    calc
      _ ≤ W q * ((2 * C) * V q) := mul_le_mul_of_nonneg_left (ih q) (unmatched_pair_nonneg h p q)
      _ = _ := by ring

/-- A common guaranteed overlap in a block is precisely a bound on
the total weight of its unmatched descendants. -/
theorem Bounds.pair_survival_from_overlap (hk : Bounds k δ) {h : X → ℝ}
    (hh : Weight h) (p : X × X) {α : ℝ}
    (overlap : α ≤ ∫ q : X × X,
      min (rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2)
        (rowDensity μ k h p.1 q.2 * rowDensity μ k h p.2 q.1) ∂(μ.prod μ)) :
    pairStep μ k h (fun _ => 1) p ≤ 1 - α := by
  let a := rowDensity μ k h p.1
  let b := rowDensity μ k h p.2
  let J := fun q : X × X => a q.1 * b q.2
  let matched := fun q : X × X => min (J q) (J q.swap)
  have j : BM J := (Replica.bm_comp (hk.rowDensity_bm (μ := μ) hh.bm p.1) measurable_fst).mul
    (Replica.bm_comp (hk.rowDensity_bm (μ := μ) hh.bm p.2) measurable_snd)
  have c : BM (fun q : X × X => J q.swap) := Replica.bm_comp j measurable_swap
  change (∫ q, (J q - matched q) * 1 ∂(μ.prod μ)) ≤ _
  simp only [mul_one]
  rw [integral_sub (f := J) (g := matched) j.int (j.int.inf c.int)]
  have one : (∫ q, J q ∂(μ.prod μ)) = 1 := by
    unfold J
    rw [integral_prod_mul a b,
      show (∫ x, a x ∂μ) = 1 from hk.rowDensity_one hh p.1,
      show (∫ x, b x ∂μ) = 1 from hk.rowDensity_one hh p.2, mul_one]
  rw [one]
  exact sub_le_sub_left overlap 1

/-- The positive comparison iterates a block survival estimate. -/
theorem Ground.pair_survival_geometric (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {q : ℝ} (hq : 0 ≤ q)
    (survival : ∀ p, pairStep μ k h (fun _ => 1) p ≤ q) (N : ℕ) (p : X × X) :
    ((pairStep μ k h)^[N]) (fun _ => 1) p ≤ q ^ N := by
  let T := pairStep μ k h
  let A : X × X → ℝ := fun _ => 1
  have bm (j : ℕ) : BM ((T^[j]) A) := by
    induction j with
    | zero => exact BM.const 1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ground.pairStep_bm hk ih
  induction N generalizing p with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have row : BM (unmatchedPair μ k h p) :=
      Replica.bm_comp (ground.unmatched_pair_bm hk) (measurable_const.prodMk measurable_id)
    have hfirst :
        (∫ y, unmatchedPair μ k h p y * (T^[j]) A y ∂(μ.prod μ)) ≤
          ∫ y, (q ^ j) * unmatchedPair μ k h p y ∂(μ.prod μ) := by
      apply integral_mono (row.mul (bm j)).int (row.int.const_mul _)
      intro y
      change unmatchedPair μ k h p y * (T^[j]) A y ≤ (q ^ j) * unmatchedPair μ k h p y
      rw [mul_comm (q ^ j)]
      exact mul_le_mul_of_nonneg_left (ih y) (unmatched_pair_nonneg h p y)
    rw [integral_const_mul] at hfirst
    calc
      _ ≤ (q ^ j) * ∫ y, unmatchedPair μ k h p y ∂(μ.prod μ) := hfirst
      _ = q ^ j * pairStep μ k h (fun _ => 1) p := by simp [pairStep]
      _ ≤ q ^ (j+1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (survival p) (pow_nonneg hq _)

theorem Bounds.pair_uniform_minorization (hk : Bounds k δ) {h : X → ℝ}
    (hh : Weight h) {a : ℝ} (a0 : 0 ≤ a)
    {w : X → ℝ} (hw : BM w) (w0 : ∀ z, 0 ≤ w z) (w1 : ∫ z, w z ∂μ = 1)
    (minor : ∀ x z, a * w z ≤ rowDensity μ k h x z) (p : X × X) :
    pairStep μ k h (fun _ => 1) p ≤ 1 - a ^ 2 := by
  apply hk.pair_survival_from_overlap hh p
  let M := fun q : X × X => w q.1 * w q.2
  let D := fun q : X × X => rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2
  let cross := fun q : X × X => D q.swap
  have hM : BM M := (Replica.bm_comp hw measurable_fst).mul (Replica.bm_comp hw measurable_snd)
  have hd : BM D := (Replica.bm_comp (hk.rowDensity_bm (μ := μ) hh.bm p.1) measurable_fst).mul
    (Replica.bm_comp (hk.rowDensity_bm (μ := μ) hh.bm p.2) measurable_snd)
  have hc : BM cross := Replica.bm_comp hd measurable_swap
  have le (q : X × X) : a ^ 2 * M q ≤ D q := by
    calc
      _ = (a * w q.1) * (a * w q.2) := by unfold M; ring
      _ ≤ _ := mul_le_mul (minor _ _) (minor _ _) (mul_nonneg a0 (w0 _))
        (hk.rowDensity_nonneg hh _ _)
  have crossLe (q : X × X) : a ^ 2 * M q ≤ cross q := by
    simpa only [M, cross, Prod.fst_swap, Prod.snd_swap, mul_comm (w q.2) (w q.1)] using le q.swap
  have integrate := integral_mono ((hM.int (μ := μ.prod μ)).const_mul (a ^ 2))
    ((hd.int (μ := μ.prod μ)).inf (hc.int (μ := μ.prod μ)))
    (fun q => le_min (le q) (crossLe q))
  change (∫ q, a ^ 2 * M q ∂(μ.prod μ)) ≤ ∫ q, min (D q) (cross q) ∂(μ.prod μ) at integrate
  rw [integral_const_mul] at integrate
  have one : ∫ q, M q ∂(μ.prod μ) = 1 := by
    unfold M
    rw [integral_prod_mul w w, w1, mul_one]
  rwa [one, mul_one] at integrate

/-- Signed crossing weight for an arbitrary normalized block. -/
def signedCross (w : X → X → ℝ) (x y : X × X) : ℝ :=
  w x.1 y.1 * w x.2 y.2 - w x.1 y.2 * w x.2 y.1

def joinedRow (μ : Measure X) (r s : X → X → ℝ) (x z : X) : ℝ :=
  ∫ y, r x y * s y z ∂μ

/-- Block gluing preserves the signed crossing identity. The common
mass at the intermediate cut cancels exactly after both continuations
are integrated. -/
theorem signed_cross_join (r s : X → X → ℝ) (hr : ∀ x, BM (r x))
    (hs : ∀ z, BM (fun y => s y z)) (x z : X × X) :
    signedCross (joinedRow μ r s) x z =
      ∫ y : X × X, max 0 (signedCross r x y) * signedCross s y z ∂(μ.prod μ) := by
  let A (y : X × X) := r x.1 y.1 * r x.2 y.2
  let C (y : X × X) := min (A y) (A y.swap)
  let F (y : X × X) := signedCross s y z
  have ha : BM A := (Replica.bm_comp (hr x.1) measurable_fst).mul
    (Replica.bm_comp (hr x.2) measurable_snd)
  have hb : BM (fun y : X × X => A y.swap) := Replica.bm_comp ha measurable_swap
  have hc : Integrable C (μ.prod μ) := ha.int.inf hb.int
  have hF : BM F := ((Replica.bm_comp (hs z.1) measurable_fst).mul
      (Replica.bm_comp (hs z.2) measurable_snd)).sub
    ((Replica.bm_comp (hs z.2) measurable_fst).mul (Replica.bm_comp (hs z.1) measurable_snd))
  obtain ⟨M, hM⟩ := hF.2
  have hCF : Integrable (fun y => C y * F y) (μ.prod μ) := by
    apply Integrable.mono' (hc.norm.mul_const M) (hc.aestronglyMeasurable.mul hF.1.aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    change ‖C y * F y‖ ≤ ‖C y‖ * M
    rw [norm_mul, Real.norm_eq_abs (F y)]
    exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _)
  have canceled : (∫ y, C y * F y ∂(μ.prod μ)) = 0 := by
    have e (y : X × X) : C y.swap * F y.swap = -(C y * F y) := by
      have hc' : C y.swap = C y := by simp only [C, Prod.swap_swap, min_comm]
      rw [hc']
      unfold F signedCross
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
    have law := integral_prod_swap (fun y => C y * F y) (μ := μ) (ν := μ)
    change (∫ y, C y.swap * F y.swap ∂(μ.prod μ)) = ∫ y, C y * F y ∂(μ.prod μ) at law
    simp_rw [e, integral_neg] at law
    linarith only [law]
  have eq (y : X × X) : max 0 (signedCross r x y) = A y - C y := by
    change max 0 (A y - A y.swap) = A y - min (A y) (A y.swap)
    rcases le_total (A y) (A y.swap) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_right h]
  simp_rw [eq, sub_mul]
  rw [integral_sub (ha.mul hF).int hCF, canceled, sub_zero]
  let u := fun y => r x.1 y * s y z.1
  let v := fun y => r x.2 y * s y z.2
  let u' := fun y => r x.1 y * s y z.2
  let v' := fun y => r x.2 y * s y z.1
  have eu : BM u := (hr x.1).mul (hs z.1)
  have ev : BM v := (hr x.2).mul (hs z.2)
  have eu' : BM u' := (hr x.1).mul (hs z.2)
  have ev' : BM v' := (hr x.2).mul (hs z.1)
  have e (y : X × X) : A y * F y = u y.1 * v y.2 - u' y.1 * v' y.2 := by
    unfold A F signedCross u v u' v'
    ring
  simp_rw [e]
  rw [integral_sub (f := fun y : X × X => u y.1 * v y.2)
      (g := fun y : X × X => u' y.1 * v' y.2) (eu.int.mul_prod ev.int) (eu'.int.mul_prod ev'.int),
    integral_prod_mul u v, integral_prod_mul u' v']
  rfl

/-- Gluing before removing the common weight saves at least as much
mass as removing it at each cut. This accounts for additional signed
cancellations across a block. -/
theorem joined_unmatched_le (r s : X → X → ℝ) (hr : ∀ x, BM (r x))
    (hs : ∀ z, BM (fun y => s y z)) (x z : X × X) :
    max 0 (signedCross (joinedRow μ r s) x z) ≤
      ∫ y : X × X, max 0 (signedCross r x y) * max 0 (signedCross s y z) ∂(μ.prod μ) := by
  let w := fun y : X × X => max 0 (signedCross r x y)
  let f := fun y : X × X => signedCross s y z
  have bm (p q : X → ℝ) (hp : BM p) (hq : BM q) :
      BM (fun y : X × X => p y.1 * q y.2) :=
    (Replica.bm_comp hp measurable_fst).mul (Replica.bm_comp hq measurable_snd)
  have hf : BM f := (bm _ _ (hs z.1) (hs z.2)).sub (bm _ _ (hs z.2) (hs z.1))
  have bound_max {g : X × X → ℝ} (hg : BM g) : BM (fun y => max 0 (g y)) := by
    obtain ⟨hm, C, cap⟩ := hg
    refine ⟨measurable_const.max hm, C, fun y => ?_⟩
    change |max 0 (g y)| ≤ C
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans (cap y)) ((le_abs_self _).trans (cap y))
  have hraw := bm _ _ (hr x.1) (hr x.2)
  have hcross := Replica.bm_comp hraw (measurable_swap : Measurable (Prod.swap : X × X → X × X))
  have hw : BM w := bound_max (hraw.sub hcross)
  rw [signed_cross_join r s hr hs]
  apply max_le
  · exact integral_nonneg fun y => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact integral_mono (hw.mul hf).int (hw.mul (bound_max hf)).int
      (fun y => mul_le_mul_of_nonneg_left (le_max_right _ _) (le_max_left _ _))

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin

noncomputable section

variable {n : Side} {a : Axis}

/-- Complete transport of the unmatched-mass iteration for the actual
finite Wilson cutoff. The explicit rate records the scale dependence
of the minorization used here. -/
theorem finite_heat_distinction_estimate {β C : ℝ} (hβ : 0 ≤ β)
    {f : Leaf SUtwo a n → ℝ} (hf : BM f) (cap : ∀ x, |f x| ≤ C)
    (N : ℕ) (p : Leaf SUtwo a n × Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR a β
    let h := top μ k
    |replicaDifference ((ratio μ k h)^[N] f) p| ≤
      (2 * C) * (1 - Real.exp (-β * slabRange a n) ^ 2) ^ N := by
  intro μ k h
  let δ := Real.exp (-β * slabRange a n)
  have hk : Bounds k δ := slab_bounds hβ
  have ground : Ground μ k (lam μ k) h := heat_ground hβ
  have hpos : 0 < ∫ x, h x ∂μ := ground.weight.int_pos
  let w := fun x => h x / (∫ y, h y ∂μ)
  have hw : BM w := by
    simpa only [w, div_eq_mul_inv] using
      ground.bm.mul (BM.const ((∫ y, h y ∂μ)⁻¹))
  have w0 (x : Leaf SUtwo a n) : 0 ≤ w x := div_nonneg (ground.weight.pos x).le hpos.le
  have w1 : ∫ x, w x ∂μ = 1 := by unfold w; rw [integral_div, div_self hpos.ne']
  have minor (x y : Leaf SUtwo a n) : δ * w y ≤ rowDensity μ k h x y := by
    unfold rowDensity
    rw [ground.eigen]
    exact heat_minor hβ x y
  have survive (q : Leaf SUtwo a n × Leaf SUtwo a n) : pairStep μ k h (fun _ => 1) q ≤ 1 - δ ^ 2 :=
    hk.pair_uniform_minorization ground.weight hk.pos.le hw w0 w1 minor q
  have rate0 : 0 ≤ 1 - δ ^ 2 := sub_nonneg.mpr (by
    have le := pow_le_pow_left₀ hk.pos.le hk.le_one 2
    simpa using le)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (cap p.1)
  exact (ground.distinction_le_survival hk hf cap N p).trans
    (mul_le_mul_of_nonneg_left (ground.pair_survival_geometric hk rate0 survive N p)
      (mul_nonneg (by norm_num) C0))

end

end Foundations.Substitutions.WilsonTick
