import Mathlib.Algebra.Order.Chebyshev
import Foundations.Substitutions.WilsonTick.CarrierLoss
import Foundations.Substitutions.WilsonTick.LongStrip
import Foundations.Substitutions.WilsonTick.FieldContinuumHistoryLoss
import Foundations.Substitutions.WilsonTick.FieldContinuumPinnedExchange
import Foundations.Substitutions.WilsonTick.FieldContinuumGaugeOrbit
import Foundations.Substitutions.WilsonTick.FieldContinuumThermalParentMatch

/-! Recurrence of a given physical collar. Reversing one anchored
collar makes the two inner boundary profiles equal. Reflection of
the long intervening history then turns their weight into a square. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}

/-- The return profile of a collar, read at its inside boundary. -/
def collarReturnProfile (μ : Measure X) (h : X → ℝ) (c : X → X → ℝ) (y : X) : ℝ :=
  (∫ x, (h x)^2 * c x y ∂μ) / (h y)^2

/-- A positive stationary observation recurs at arbitrarily distant
even times. The lower bound is its squared stationary mass and
requires no decay estimate. -/
theorem Ground.vacuum_even_recurrence (hk : Bounds k δ)
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x) {f : X → ℝ} (hf : BM f) (m : ℕ) :
    (vac μ h f)^2 ≤ vac μ h (fun x => f x * ((ratio μ k h)^[2*m]) f x) := by
  let P := ratio μ k h
  have BMiter (n : ℕ) : BM ((P^[n]) f) := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm G.weight ih
  have mean (n : ℕ) : vac μ h ((P^[n]) f) = vac μ h f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have e := G.stationary hk symm (BMiter n)
      exact (congrArg (fun x : ℝ => x / ∫ x, (h x)^2 ∂μ) e).trans ih
  rw [G.vacuum_even_moment hk symm hf m]
  let v := (P^[m]) f
  let Z := ∫ x, (h x)^2 ∂μ
  let M := ∫ x, (h x)^2 * v x ∂μ
  let S := ∫ x, (h x)^2 * (v x*v x) ∂μ
  have Z0 := G.sq_int_pos (μ := μ)
  have I0 : Integrable (fun x => (h x)^2) μ := G.sq_bm.int
  have I1 : Integrable (fun x => (h x)^2 * v x) μ := (G.sq_bm.mul (BMiter m)).int
  have I2 : Integrable (fun x => (h x)^2 * (v x*v x)) μ :=
    (G.sq_bm.mul ((BMiter m).mul (BMiter m))).int
  have variance : 0 ≤ S - (2*(M/Z))*M + (M/Z)^2*Z := by
    have p (x : X) : 0 ≤ (h x)^2 * (v x - M/Z)^2 := by positivity
    have E (x : X) : (h x)^2 * (v x - M/Z)^2 =
        (h x)^2 * (v x*v x) - (2*(M/Z))*((h x)^2 * v x) + (M/Z)^2*(h x)^2 := by ring
    have r : 0 ≤ ∫ x, (h x)^2 * (v x - M/Z)^2 ∂μ :=
      integral_nonneg p
    simp_rw [E] at r
    rw [integral_add
      (f := fun x => (h x)^2 * (v x*v x) - (2*(M/Z))*((h x)^2 * v x))
      (g := fun x => (M/Z)^2*(h x)^2)
      (I2.sub (I1.const_mul _)) (I0.const_mul _),
      integral_sub (f := fun x => (h x)^2 * (v x*v x))
        (g := fun x => (2*(M/Z))*((h x)^2 * v x)) I2 (I1.const_mul _),
      integral_const_mul, integral_const_mul] at r
    exact r
  rw [← mean m]
  change (M/Z)^2 ≤ S/Z
  apply (le_div_iff₀ Z0).2
  have eq : S - (2*(M/Z))*M + (M/Z)^2*Z = S - (M/Z)^2*Z := by
    field_simp
    ring
  linarith only [eq,variance]

private theorem collar_profile_bm (hk : Bounds k δ) (G : Ground μ k l h)
    {c : X → X → ℝ} (bc : BM (Function.uncurry c))
    (c0 : ∀ x y, 0 ≤ c x y) (c1 : ∀ x y, c x y ≤ rowDensity μ k h x y)
    (symm : ∀ x y, k x y = k y x) : BM (collarReturnProfile μ h c) := by
  have joint : BM (fun p : X × X => (h p.1)^2 * c p.1 p.2) :=
    (Replica.bm_comp G.sq_bm measurable_fst).mul bc
  have bal (x y : X) :
      (h x)^2 * rowDensity μ k h x y = (h y)^2 * rowDensity μ k h y x := by
    unfold rowDensity
    rw [G.eigen,G.eigen,symm x y]
    field_simp [G.lam_pos.ne', (G.weight.pos x).ne', (G.weight.pos y).ne']
  refine ⟨joint.1.stronglyMeasurable.integral_prod_left'.measurable.div G.sq_bm.1,1,fun y => ?_⟩
  have cBM : BM (fun x => (h x)^2 * c x y) :=
    Replica.bm_comp joint (measurable_id.prodMk measurable_const)
  have rBM : BM (fun x => (h y)^2 * rowDensity μ k h y x) :=
    (BM.const _).mul (hk.rowDensity_bm G.bm y)
  have u : (∫ x, (h x)^2*c x y ∂μ) ≤ (h y)^2 := by
    have I : (∫ x, (h x)^2*c x y ∂μ) ≤ ∫ x, (h y)^2*rowDensity μ k h y x ∂μ :=
      integral_mono cBM.int rBM.int fun x => by
        rw [← bal]
        exact mul_le_mul_of_nonneg_left (c1 x y) (sq_nonneg _)
    rw [integral_const_mul,hk.rowDensity_one G.weight,mul_one] at I
    exact I
  unfold collarReturnProfile
  rw [abs_of_nonneg (div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (c0 x y))
    (sq_nonneg _))]
  exact (div_le_one (sq_pos_of_pos (G.weight.pos y))).2 u

/-- First use a collar, then run an arbitrary even number of
interior steps, then use its reciprocal collar. The actual
stationary mass is bounded below by the square of the local
anchor mass. -/
theorem Ground.reciprocal_collar_recurrence (hk : Bounds k δ)
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {c : X → X → ℝ} (bc : BM (Function.uncurry c))
    (c0 : ∀ x y, 0 ≤ c x y) (c1 : ∀ x y, c x y ≤ rowDensity μ k h x y)
    (m : ℕ) :
    let F := collarReturnProfile μ h c
    let P := ratio μ k h
    (vac μ h F)^2 ≤
      vac μ h (fun x => ∫ y, c x y * (P^[2*m]) F y ∂μ) := by
  intro F P
  have bf : BM F := collar_profile_bm hk G bc c0 c1 symm
  have bm (j : ℕ) : BM ((P^[j]) F) := by
    induction j with
    | zero => exact bf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hk.ratio_bm G.weight ih
  let b := (P^[2*m]) F
  have joint : BM (fun p : X × X => (h p.1)^2 * c p.1 p.2 * b p.2) :=
    ((Replica.bm_comp G.sq_bm measurable_fst).mul bc).mul
      (Replica.bm_comp (bm (2*m)) measurable_snd)
  have e : vac μ h (fun x => ∫ y, c x y * b y ∂μ) =
      vac μ h (fun y => F y * b y) := by
    unfold vac
    congr 1
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (f := fun x y => (h x)^2 * (c x y * b y))
      (by
        change Integrable (fun p : X × X => (h p.1)^2 * (c p.1 p.2 * b p.2)) (μ.prod μ)
        simpa only [mul_assoc] using joint.int (μ := μ.prod μ))]
    apply integral_congr_ae
    filter_upwards with y
    simp_rw [← mul_assoc,integral_mul_const]
    change _ = (h y)^2 * collarReturnProfile μ h c y * b y
    unfold collarReturnProfile
    field_simp [(G.weight.pos y).ne']
  exact (G.vacuum_even_recurrence hk symm bf m).trans_eq e.symm

/-- Read the far collar backwards and exchange its outer endpoint.
The inward endpoint stays in the physical transfer state space. -/
def twistedCollar (h : X → ℝ) (S : X → X) (c : X → X → ℝ) (y x : X) : ℝ :=
  (h x)^2 * c (S x) y / (h y)^2

theorem Ground.twisted_collar_recurrence (hk : Bounds k δ)
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (S : X ≃ᵐ X) (sp : MeasurePreserving S μ μ) (si : ∀ x, S (S x) = x)
    (sh : ∀ x, h (S x) = h x)
    {c : X → X → ℝ} (bc : BM (Function.uncurry c)) (c0 : ∀ x y, 0 ≤ c x y)
    (direct : ∀ x y, c x y ≤ rowDensity μ k h x y)
    (crossed : ∀ x y, c x y ≤ rowDensity μ k h (S x) y) (m : ℕ) :
    let F := collarReturnProfile μ h c
    let P := ratio μ k h
    (∀ y x, 0 ≤ twistedCollar h S c y x ∧ twistedCollar h S c y x ≤ rowDensity μ k h y x) ∧
      (vac μ h F)^2 ≤ vac μ h (fun x =>
        ∫ y, c x y * (P^[2*m]) (fun z => ∫ w, twistedCollar h S c z w ∂μ) y ∂μ) := by
  intro F P
  constructor
  · intro y x
    refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (c0 _ _)) (sq_nonneg _), ?_⟩
    unfold twistedCollar
    have cap := crossed (S x) y
    rw [si] at cap
    apply (div_le_iff₀ (sq_pos_of_pos (G.weight.pos y))).2
    calc
      _ ≤ (h x)^2 * rowDensity μ k h x y :=
        mul_le_mul_of_nonneg_left cap (sq_nonneg _)
      _ = rowDensity μ k h y x * (h y)^2 := by
        unfold rowDensity
        rw [G.eigen, G.eigen, symm x y]
        field_simp [G.lam_pos.ne', (G.weight.pos x).ne', (G.weight.pos y).ne']
  · have inward : (fun z => ∫ w, twistedCollar h S c z w ∂μ) = F := by
      funext z
      unfold twistedCollar F collarReturnProfile
      rw [integral_div]
      congr 1
      have e := sp.integral_comp' (fun w => (h w)^2 * c w z)
      simpa only [sh] using e
    rw [inward]
    exact G.reciprocal_collar_recurrence hk symm bc c0 direct m

/-- A marked signed return class is admissible under both outer
orientations by taking their common part. -/
def commonOuterCollar (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (S : X → X) (mark : X → X → ℝ) (x y : X) : ℝ :=
  min (rowDensity μ k h x y) (rowDensity μ k h (S x) y) * mark x y

theorem Ground.common_outer_collar_bounds (hk : Bounds k δ) (G : Ground μ k l h)
    (S : X → X) {mark : X → X → ℝ} (m0 : ∀ x y, 0 ≤ mark x y) (m1 : ∀ x y, mark x y ≤ 1)
    (x y : X) :
    0 ≤ commonOuterCollar μ k h S mark x y ∧
    commonOuterCollar μ k h S mark x y ≤ rowDensity μ k h x y ∧
    commonOuterCollar μ k h S mark x y ≤ rowDensity μ k h (S x) y := by
  have n := le_min (hk.rowDensity_nonneg (μ := μ) G.weight x y)
    (hk.rowDensity_nonneg (μ := μ) G.weight (S x) y)
  have t := mul_le_of_le_one_right n (m1 x y)
  exact ⟨mul_nonneg n (m0 x y), t.trans (min_le_left _ _), t.trans (min_le_right _ _)⟩

theorem Ground.common_outer_collar_bm (hk : Bounds k δ) (G : Ground μ k l h)
    (S : X → X) (sm : Measurable S)
    {mark : X → X → ℝ} (bm : BM (Function.uncurry mark)) :
    BM (Function.uncurry (commonOuterCollar μ k h S mark)) := by
  have kt : BM (Function.uncurry k) :=
    ⟨hk.meas.measurable, 1, fun p =>
      (abs_of_nonneg (hk.pos.le.trans (hk.low p.1 p.2))).trans_le (hk.high p.1 p.2)⟩
  obtain ⟨b, b0, hb⟩ := G.low
  have ih : BM (fun x => (l * h x)⁻¹) := by
    refine ⟨(G.bm.1.const_mul l).inv, (l*b)⁻¹, fun x => ?_⟩
    rw [abs_of_nonneg (inv_nonneg.mpr (mul_pos G.lam_pos (G.weight.pos x)).le)]
    exact inv_anti₀ (mul_pos G.lam_pos b0) (mul_le_mul_of_nonneg_left (hb x) G.lam_pos.le)
  have row : BM (Function.uncurry (rowDensity μ k h)) := by
    have e (p : X × X) : rowDensity μ k h p.1 p.2 = k p.1 p.2 * h p.2 * (l * h p.1)⁻¹ := by
      unfold rowDensity
      rw [G.eigen, div_eq_mul_inv]
    have eq : Function.uncurry (rowDensity μ k h) =
        (fun p : X × X => k p.1 p.2 * h p.2 * (l * h p.1)⁻¹) := funext e
    rw [eq]
    exact (kt.mul (Replica.bm_comp G.bm measurable_snd)).mul (Replica.bm_comp ih measurable_fst)
  have other := Replica.bm_comp row (sm.comp measurable_fst |>.prodMk measurable_snd)
  obtain ⟨B, hB⟩ := row.2
  obtain ⟨A, hA⟩ := other.2
  have bh : BM (fun p : X × X => min (rowDensity μ k h p.1 p.2)
      (rowDensity μ k h (S p.1) p.2)) := by
    refine ⟨row.1.min other.1, max B A, fun p => ?_⟩
    rcases le_total (rowDensity μ k h p.1 p.2) (rowDensity μ k h (S p.1) p.2) with H | H
    · exact (congrArg abs (min_eq_left H)).le.trans ((hB p).trans (le_max_left _ _))
    · exact (congrArg abs (min_eq_right H)).le.trans ((hA p).trans (le_max_right _ _))
  exact bh.mul bm

/-- Finite return classes incur only the Cauchy–Schwarz loss in
the number of classes, uniformly in the intervening time. -/
theorem Ground.finite_collar_recurrence {J : Type*} (classes : Finset J) (hk : Bounds k δ)
    (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (S : X ≃ᵐ X) (sp : MeasurePreserving S μ μ) (si : ∀ x, S (S x) = x)
    (sh : ∀ x, h (S x) = h x)
    (c : J → X → X → ℝ) (bc : ∀ i ∈ classes, BM (Function.uncurry (c i)))
    (c0 : ∀ i ∈ classes, ∀ x y, 0 ≤ c i x y)
    (direct : ∀ i ∈ classes, ∀ x y, c i x y ≤ rowDensity μ k h x y)
    (crossed : ∀ i ∈ classes, ∀ x y, c i x y ≤ rowDensity μ k h (S x) y) (m : ℕ) :
    let F := fun i => collarReturnProfile μ h (c i)
    let P := ratio μ k h
    (∑ i ∈ classes, vac μ h (F i))^2 ≤
      (classes.card : ℝ) * ∑ i ∈ classes, vac μ h (fun x => ∫ y,
        c i x y * (P^[2*m]) (fun z => ∫ w, twistedCollar h S (c i) z w ∂μ) y ∂μ) := by
  intro F P
  refine (sq_sum_le_card_mul_sum_sq (s := classes) (f := fun i => vac μ h (F i))).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => (G.twisted_collar_recurrence hk symm S sp si sh
      (bc i hi) (c0 i hi) (direct i hi) (crossed i hi) m).2) (Nat.cast_nonneg _)

/-- The vacuum factors cancel in the two orientations of a seam,
so the physical log action is already read by the symmetric
unnormalized kernel. -/
theorem Ground.paired_row_log_action_eq_kernel (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (p q : X × X) :
    pairedRowLogAction (rowDensity μ k h) p q = pairedRowLogAction k p q := by
  let d := h q.1 * h q.2 / ((l*h p.1)*(l*h p.2))
  have d0 : 0 < d := div_pos (mul_pos (G.weight.pos _) (G.weight.pos _))
    (mul_pos (mul_pos G.lam_pos (G.weight.pos _)) (mul_pos G.lam_pos (G.weight.pos _)))
  have e : pairedRow (rowDensity μ k h) p q = d * pairedRow k p q := by
    unfold pairedRow rowDensity d
    rw [G.eigen, G.eigen]
    field_simp [(G.weight.pos p.1).ne', (G.weight.pos p.2).ne', G.lam_pos.ne']
  have er : pairedRow (rowDensity μ k h) p.swap q = d * pairedRow k p.swap q := by
    unfold pairedRow rowDensity d
    dsimp only [Prod.swap, Prod.fst, Prod.snd]
    rw [G.eigen, G.eigen]
    field_simp [(G.weight.pos p.1).ne', (G.weight.pos p.2).ne', G.lam_pos.ne']
  have nz (x y : X × X) : pairedRow k x y ≠ 0 :=
    mul_ne_zero (hk.pos.trans_le (hk.low _ _)).ne' (hk.pos.trans_le (hk.low _ _)).ne'
  unfold pairedRowLogAction
  rw [e, er, Real.log_mul d0.ne' (nz _ _), Real.log_mul d0.ne' (nz _ _)]
  ring

/-- Reflection reverses the sign on the opposite collar of the
physical bridge. The statement is in terms of the actual rows. -/
theorem Ground.paired_row_log_action_reciprocal (hk : Bounds k δ)
    {l : ℝ} {h : X → ℝ} (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (p q : X × X) :
    pairedRowLogAction (rowDensity μ k h) q.swap p =
      -pairedRowLogAction (rowDensity μ k h) p q := by
  rw [G.paired_row_log_action_eq_kernel hk, G.paired_row_log_action_eq_kernel hk]
  have e : pairedRow k q.swap p = pairedRow k p.swap q := by
    unfold pairedRow
    dsimp only [Prod.swap, Prod.fst, Prod.snd]
    rw [symm q.2 p.1, symm q.1 p.2, mul_comm]
  have er : pairedRow k q p = pairedRow k p q := by
    unfold pairedRow
    rw [symm q.1 p.1, symm q.2 p.2]
  unfold pairedRowLogAction
  rw [e, Prod.swap_swap, er, neg_sub]


end
end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped Quaternion

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}

/-- The physical transfer for two independently sampled histories. -/
def collarPairKernel (k : X → X → ℝ) (p q : X × X) : ℝ :=
  k p.1 q.1 * k p.2 q.2

def collarPairGround (h : X → ℝ) (p : X × X) : ℝ :=
  h p.1 * h p.2

omit [Nonempty X] in
theorem collar_pair_bounds (hk : Bounds k δ) :
    Bounds (collarPairKernel k) (δ*δ) where
  meas := (hk.meas.comp_measurable (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    (hk.meas.comp_measurable (measurable_fst.snd.prodMk measurable_snd.snd))
  pos := mul_pos hk.pos hk.pos
  low p q := mul_le_mul (hk.low p.1 q.1) (hk.low p.2 q.2) hk.pos.le
    (hk.pos.le.trans (hk.low p.1 q.1))
  high p q := mul_le_one₀ (hk.high p.1 q.1)
    (hk.pos.le.trans (hk.low p.2 q.2)) (hk.high p.2 q.2)

theorem collar_pair_ground (G : Ground μ k l h) :
    Ground (μ.prod μ) (collarPairKernel k) (l*l) (collarPairGround h) where
  bm := (Replica.bm_comp G.bm measurable_fst).mul (Replica.bm_comp G.bm measurable_snd)
  low := by
    obtain ⟨c, hc, H⟩ := G.low
    exact ⟨c*c, mul_pos hc hc, fun p => mul_le_mul (H p.1) (H p.2) hc.le (hc.le.trans (H p.1))⟩
  lam_pos := mul_pos G.lam_pos G.lam_pos
  eigen p := by
    unfold op
    calc
      (∫ q, collarPairKernel k p q * collarPairGround h q ∂μ.prod μ) =
          ∫ q : X × X, (k p.1 q.1 * h q.1) * (k p.2 q.2 * h q.2) ∂μ.prod μ := by
        congr 1
        funext q
        unfold collarPairKernel collarPairGround
        ring
      _ = op μ k h p.1 * op μ k h p.2 := integral_prod_mul (fun x => k p.1 x * h x) (fun y => k p.2 y * h y)
      _ = _ := by rw [G.eigen, G.eigen]; unfold collarPairGround; ring

theorem collar_pair_row (G : Ground μ k l h) (p q : X × X) :
    rowDensity (μ.prod μ) (collarPairKernel k) (collarPairGround h) p q =
      rowDensity μ k h p.1 q.1 * rowDensity μ k h p.2 q.2 := by
  unfold rowDensity
  rw [(collar_pair_ground G).eigen, G.eigen, G.eigen]
  unfold collarPairKernel collarPairGround
  field_simp [G.lam_pos.ne', (G.weight.pos p.1).ne', (G.weight.pos p.2).ne']

set_option maxHeartbeats 700000 in
/-- The marked near and reciprocal far collars of a two-sheet
history use the product of the actual normalized physical rows.
This is independent of any representative used to compute a row. -/
theorem Doeblin.Ground.paired_collar_path_recurrence {X : Type*}
    [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (hk : Bounds k δ) (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    (mark : (X × X) → (X × X) → ℝ) (mb : BM (Function.uncurry mark))
    (m0 : ∀ x y, 0 ≤ mark x y) (m1 : ∀ x y, mark x y ≤ 1) (m : ℕ) :
    let ν := μ.prod μ
    let H := collarPairGround h
    let D := collarPairKernel k
    let R := rowDensity μ k h
    let J := pairedRow R
    let c := commonOuterCollar ν D H Prod.swap mark
    let near := fun p : (X × X) × (X × X) => c p.1 p.2 / J p.1 p.2
    let far := fun p : (X × X) × (X × X) => twistedCollar H Prod.swap c p.1 p.2 / J p.1 p.2
    BM near ∧ BM far ∧ (∀ p, 0 ≤ near p ∧ near p ≤ 1 ∧ 0 ≤ far p ∧ far p ≤ 1) ∧
      (vac ν H (collarReturnProfile ν H c))^2 ≤ vac ν H
        (fun p => ∫ q : Fin (2*m+2) → X × X, wilsonHistoryDensity J p q *
          (near (p,q 0) * far (wilsonHistoryFinalPair p q)) ∂(Measure.pi fun _ => ν)) := by
  intro ν H D R J c near far
  let gp := collar_pair_ground G
  let kp := collar_pair_bounds hk
  have sym (x y : X × X) : D x y = D y x := by
    unfold D collarPairKernel
    rw [symm x.1 y.1, symm x.2 y.2]
  have row (x y : X × X) : rowDensity ν D H x y = J x y := collar_pair_row G x y
  have rowEq : rowDensity ν D H = J := funext (fun x => funext (row x))
  have row0 (x y) : 0 < J x y := by
    rw [← row]
    unfold rowDensity
    exact div_pos (mul_pos (kp.pos.trans_le (kp.low x y)) (gp.weight.pos _)) (kp.op_pos gp.weight x)
  have JB : BM (Function.uncurry J) := rowEq ▸ gp.row_joint_bm kp
  have cb := gp.common_outer_collar_bm kp Prod.swap measurable_swap mb
  have bound (x y) := gp.common_outer_collar_bounds kp Prod.swap m0 m1 x y
  have gswap (p : X × X) : H p.swap = H p := mul_comm _ _
  have recurrence := gp.twisted_collar_recurrence kp sym MeasurableEquiv.prodComm
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)) (fun _ => rfl) gswap cb
    (fun x y => (bound x y).1) (fun x y => (bound x y).2.1) (fun x y => (bound x y).2.2) m
  have nr (p) : 0 ≤ near p ∧ near p ≤ 1 :=
    ⟨div_nonneg (bound _ _).1 (row0 _ _).le,
      (div_le_one (row0 _ _)).mpr ((bound _ _).2.1.trans_eq (row _ _))⟩
  have fr (p) : 0 ≤ far p ∧ far p ≤ 1 :=
    ⟨div_nonneg (recurrence.1 _ _).1 (row0 _ _).le,
      (div_le_one (row0 _ _)).mpr ((recurrence.1 _ _).2.trans_eq (row _ _))⟩
  have nb : BM near := by
    refine ⟨cb.1.div JB.1,1,fun p => ?_⟩
    rw [abs_of_nonneg (nr p).1]
    exact (nr p).2
  have fb : BM far := by
    have cc : Measurable (fun p : (X × X) × (X × X) => c p.2.swap p.1) :=
      cb.1.comp ((measurable_swap.comp measurable_snd).prodMk measurable_fst)
    have fm : Measurable (fun p : (X × X) × (X × X) => twistedCollar H Prod.swap c p.1 p.2) :=
      ((gp.sq_bm.1.comp measurable_snd).mul cc).div (gp.sq_bm.1.comp measurable_fst)
    refine ⟨fm.div JB.1,1,fun p => ?_⟩
    rw [abs_of_nonneg (fr p).1]
    exact (fr p).2
  refine ⟨nb,fb,fun p => ⟨(nr p).1,(nr p).2,(fr p).1,(fr p).2⟩,?_⟩
  let P := ratio ν D H
  have ne (x y : X × X) : J x y * near (x,y) = c x y := by
    change J x y * (c x y / J x y) = _
    field_simp [(row0 x y).ne']
  have fe (x y : X × X) : J x y * far (x,y) = twistedCollar H Prod.swap c x y := by
    change J x y * (twistedCollar H Prod.swap c x y / J x y) = _
    field_simp [(row0 x y).ne']
  have op : (fun (g : X × X → ℝ) z => ∫ y, J z y * g y ∂ν) = P := by
    funext g z
    simp_rw [← row]
    exact integral_rowDensity_mul _ _ _
  have path (p : X × X) :
      (∫ q : Fin (2*m+2) → X × X, wilsonHistoryDensity J p q *
        (near (p,q 0) * far (wilsonHistoryFinalPair p q)) ∂(Measure.pi fun _ => ν)) =
      ∫ y, c p y * (P^[2*m]) (fun z => ∫ w, twistedCollar H Prod.swap c z w ∂ν) y ∂ν := by
    rw [wilson_history_two_collar_integral ν J JB near far nb fb, op]
    simp_rw [ne, fe]
  simp_rw [path]
  exact recurrence.2

variable {a : Axis} {n : Side}

private theorem temporal_collar_symm (β : ℝ) (x y : Leaf SUtwo a n) :
    Slice.weight a β x y 1 = Slice.weight a β y x 1 := by
  rw [weight_one, weight_one]
  have e : kin a β x y = kin a β y x := by
    rw [kin_prod, kin_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [← SUtwo.price_inv (x p * (y p)⁻¹)]
    congr 2
    group
  rw [e]
  ring

/-- Recurrence of a fixed transport applied to the two full endpoint
fields. A mark can measure a neighborhood of that transport while
keeping its value fixed through every intervening pair step. -/
theorem wilson_full_cut_recurrence {β : ℝ} (hβ : 0 ≤ β)
    {f : Leaf SUtwo a n × Leaf SUtwo a n → ℝ} (hf : BM f) (m : ℕ) :
    let μ := trans n SUtwo a
    let h := collarPairGround (top μ (heatR a β))
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    (vac (μ.prod μ) h f)^2 ≤ vac (μ.prod μ) h
      (fun x => f x * ((ratio (μ.prod μ) D h)^[2*m]) f x) := by
  intro μ h D
  have hk := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  have G := collar_pair_ground (temporal_kernel_ground (a := a) (n := n) hβ)
  have symm (x y : Leaf SUtwo a n × Leaf SUtwo a n) : D x y = D y x := by
    dsimp only [D, collarPairKernel]
    rw [temporal_collar_symm β x.1 y.1, temporal_collar_symm β x.2 y.2]
  exact G.vacuum_even_recurrence hk symm hf m

/-- The cut reads all link discrepancies in one fixed relative frame. -/
def fullCutTransportDefect (u : Thread SUtwo a n) (x : Leaf SUtwo a n × Leaf SUtwo a n) : ℝ :=
  sourceDiscrepancy (repaint a x.1 u) x.2

def fullCutTransportMark (u : Thread SUtwo a n) (r : ℝ) (x : Leaf SUtwo a n × Leaf SUtwo a n) : ℝ :=
  {p : Leaf SUtwo a n × Leaf SUtwo a n | fullCutTransportDefect u p ≤ r}.indicator (fun _ => 1) x

set_option maxHeartbeats 1200000 in
theorem full_cut_transport_mark_bm (u : Thread SUtwo a n) (r : ℝ) :
    BM (fullCutTransportMark u r) := by
  have rep : Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n => repaint a p.1 u) := by
    apply continuous_pi
    intro e
    change Continuous (fun p : Leaf SUtwo a n × Leaf SUtwo a n =>
      u e.1 * p.1 e * (u (forward a e.1 e.2))⁻¹)
    exact (continuous_const.mul ((continuous_apply e).comp continuous_fst)).mul continuous_const
  have liftc (e : Tile a n) : Continuous (fun X : Leaf SUtwo a n =>
      (Orient.lift (X e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  have c : Continuous (fullCutTransportDefect u) :=
    continuous_finsetSum _ fun e _ => (((liftc e).comp rep).sub ((liftc e).comp continuous_snd)).norm
  have hs : MeasurableSet {p : Leaf SUtwo a n × Leaf SUtwo a n | fullCutTransportDefect u p ≤ r} :=
    measurableSet_le c.measurable measurable_const
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  change |{p : Leaf SUtwo a n × Leaf SUtwo a n | fullCutTransportDefect u p ≤ r}.indicator
    (fun _ => (1 : ℝ)) x| ≤ 1
  by_cases hx : x ∈ {p : Leaf SUtwo a n × Leaf SUtwo a n | fullCutTransportDefect u p ≤ r}
  · rw [Set.indicator_of_mem hx]
    norm_num
  · rw [Set.indicator_of_notMem hx]
    norm_num

/-- Full endpoint mismatch bounds the exact action of the transported
exchange. The interior length does not enter this estimate. -/
theorem transported_cut_action_bound (β : ℝ) (X W : History a n)
    (u : Thread SUtwo a n) (s t : ℕ) :
    let Y (j : ℕ) := repaint a (W j) u⁻¹
    |β * (stripContact (X s) (Y s) (X (s+1)) (Y (s+1)) +
          stripContact (X t) (Y t) (X (t+1)) (Y (t+1)))| ≤
      2 * |β| * (fullCutTransportDefect u⁻¹ (W s, X s) +
                 fullCutTransportDefect u⁻¹ (W (t+1), X (t+1))) := by
  intro Y
  have diameter (A B : Leaf SUtwo a n) (e : Tile a n) :
      ‖(Orient.lift (A e) : ℍ[ℝ]) - (Orient.lift (B e) : ℍ[ℝ])‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by rw [Orient.lift_norm, Orient.lift_norm]; norm_num)
  have entry : |stripContact (X s) (Y s) (X (s+1)) (Y (s+1))| ≤
      2 * fullCutTransportDefect u⁻¹ (W s, X s) := by
    refine (strip_contact_bound _ _ _ _).trans ?_
    unfold fullCutTransportDefect sourceDiscrepancy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    change ‖(Orient.lift (X s e) : ℍ[ℝ]) - Orient.lift (Y s e)‖ * _ ≤
      2 * ‖(Orient.lift (Y s e) : ℍ[ℝ]) - Orient.lift (X s e)‖
    rw [norm_sub_rev (Orient.lift (Y s e) : ℍ[ℝ]) (Orient.lift (X s e)), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (diameter (X (s+1)) (Y (s+1)) e) (norm_nonneg _)
  have exit : |stripContact (X t) (Y t) (X (t+1)) (Y (t+1))| ≤
      2 * fullCutTransportDefect u⁻¹ (W (t+1), X (t+1)) := by
    refine (strip_contact_bound _ _ _ _).trans ?_
    unfold fullCutTransportDefect sourceDiscrepancy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    change _ * ‖(Orient.lift (X (t+1) e) : ℍ[ℝ]) - Orient.lift (Y (t+1) e)‖ ≤
      2 * ‖(Orient.lift (Y (t+1) e) : ℍ[ℝ]) - Orient.lift (X (t+1) e)‖
    rw [norm_sub_rev (Orient.lift (Y (t+1) e) : ℍ[ℝ]) (Orient.lift (X (t+1) e))]
    exact mul_le_mul_of_nonneg_right (diameter (X t) (Y t) e) (norm_nonneg _)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add entry exit))
    (abs_nonneg _)).trans_eq ?_
  ring

/-- The far cut reverses chronological order and exchanges only its
outer endpoint. The real Wilson seam action changes sign. -/
theorem strip_contact_reverse_outer (p q : Leaf SUtwo a n × Leaf SUtwo a n) :
    stripContact q.1 q.2 p.2 p.1 = -stripContact p.1 p.2 q.1 q.2 := by
  unfold stripContact
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [← neg_sub (Orient.lift (p.1 e) : ℍ[ℝ]) (Orient.lift (p.2 e)), inner_neg_right, real_inner_comm]

set_option maxHeartbeats 900000 in
/-- The matched collar weights are subdensities of the actual
two-sheet Wilson law. The mark can record a signed return type. -/
theorem wilson_twisted_collar_recurrence {β : ℝ} (hβ : 0 ≤ β)
    (mark : (Leaf SUtwo a n × Leaf SUtwo a n) → (Leaf SUtwo a n × Leaf SUtwo a n) → ℝ)
    (bm : BM (Function.uncurry mark))
    (m0 : ∀ x y, 0 ≤ mark x y) (m1 : ∀ x y, mark x y ≤ 1) (m : ℕ) :
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let k := fun X Y => Slice.weight a β X Y 1
    let h := collarPairGround (top μ (heatR a β))
    let D := collarPairKernel k
    let c := commonOuterCollar ν D h Prod.swap mark
    let F := collarReturnProfile ν h c
    let P := ratio ν D h
    (∀ y x, 0 ≤ twistedCollar h Prod.swap c y x ∧
      twistedCollar h Prod.swap c y x ≤ temporalRow β y.1 x.1 * temporalRow β y.2 x.2) ∧
    (vac ν h F)^2 ≤ vac ν h (fun x =>
      ∫ y, c x y * (P^[2*m]) (fun z => ∫ w, twistedCollar h Prod.swap c z w ∂ν) y ∂ν) := by
  intro μ ν k h D c F P
  have hk := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  have G₀ := temporal_kernel_ground (a := a) (n := n) hβ
  have G := collar_pair_ground G₀
  have symm (x y : Leaf SUtwo a n × Leaf SUtwo a n) : D x y = D y x := by
    unfold D collarPairKernel k
    rw [temporal_collar_symm β x.1 y.1, temporal_collar_symm β x.2 y.2]
  have bc : BM (Function.uncurry c) :=
    G.common_outer_collar_bm hk Prod.swap (measurable_snd.prodMk measurable_fst) bm
  have b x y := G.common_outer_collar_bounds hk Prod.swap m0 m1 x y
  have H := G.twisted_collar_recurrence hk symm MeasurableEquiv.prodComm
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)) (fun _ => rfl)
    (fun x => mul_comm (top μ (heatR a β) x.2) (top μ (heatR a β) x.1)) bc
    (fun x y => (b x y).1) (fun x y => (b x y).2.1) (fun x y => (b x y).2.2) m
  dsimp only at H
  refine ⟨fun y x => ?_, H.2⟩
  rw [temporal_row_ground_density, temporal_row_ground_density, ← collar_pair_row G₀]
  exact H.1 y x

/-- Marking a bounded-action class retains a definite fraction of its
direct mass under the crossed orientation. The exponent uses only
the signed seam action, with no volume term. -/
theorem wilson_common_outer_collar_mass {β C : ℝ} (hβ : 0 ≤ β) (C0 : 0 ≤ C)
    (mark : (Leaf SUtwo a n × Leaf SUtwo a n) → (Leaf SUtwo a n × Leaf SUtwo a n) → ℝ)
    (p q : Leaf SUtwo a n × Leaf SUtwo a n) (mark0 : 0 ≤ mark p q)
    (cap : |β * stripContact p.1 p.2 q.1 q.2| ≤ C) :
    let μ := trans n SUtwo a
    let h := collarPairGround (top μ (heatR a β))
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    Real.exp (-C) * (temporalRow β p.1 q.1 * temporalRow β p.2 q.2 * mark p q) ≤
      commonOuterCollar (μ.prod μ) D h Prod.swap mark p q := by
  intro μ h D
  have G := temporal_kernel_ground (a := a) (n := n) hβ
  have row (x y : Leaf SUtwo a n × Leaf SUtwo a n) :
      rowDensity (μ.prod μ) D h x y = temporalRow β x.1 y.1 * temporalRow β x.2 y.2 := by
    simp_rw [temporal_row_ground_density]
    exact collar_pair_row G x y
  have cross := temporal_cross_cost β p.1 p.2 q.1 q.2
  have direct0 : 0 ≤ temporalRow β p.1 q.1 * temporalRow β p.2 q.2 := by
    rw [← row]
    exact (collar_pair_bounds (temporal_kernel_bounds hβ)).rowDensity_nonneg
      (collar_pair_ground G).weight p q
  unfold commonOuterCollar
  rw [row, row, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ mark0
  apply le_min
  · exact mul_le_of_le_one_left direct0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr C0))
  · change _ ≤ temporalRow β p.2 q.1 * temporalRow β p.1 q.2
    rw [mul_comm (temporalRow β p.2 q.1), cross]
    rw [neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ((le_abs_self _).trans cap))) direct0

/-- The mark reads the signed seam action before the outer swap. -/
def signedCollarBin (β b ε : ℝ) (p q : Leaf SUtwo a n × Leaf SUtwo a n) : ℝ :=
  (actionSet β b ε).indicator (fun _ => 1) (p,q)
where
  actionSet (β b ε : ℝ) : Set ((Leaf SUtwo a n × Leaf SUtwo a n) ×
      (Leaf SUtwo a n × Leaf SUtwo a n)) :=
    {pq | β * stripContact pq.1.1 pq.1.2 pq.2.1 pq.2.2 ∈ Set.Icc b (b + ε)}

theorem signed_collar_bin_bm (β b ε : ℝ) :
    BM (Function.uncurry (signedCollarBin (a := a) (n := n) β b ε)) := by
  let Y := Leaf SUtwo a n × Leaf SUtwo a n
  have liftc (e : Tile a n) : Continuous (fun X : Leaf SUtwo a n =>
      (Orient.lift (X e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  have act : Continuous (fun pq : Y × Y => β * stripContact pq.1.1 pq.1.2 pq.2.1 pq.2.2) := by
    apply continuous_const.mul
    unfold stripContact
    exact continuous_finsetSum _ fun e _ =>
      (((liftc e).comp continuous_fst.fst).sub ((liftc e).comp continuous_fst.snd)).inner
        (((liftc e).comp continuous_snd.fst).sub ((liftc e).comp continuous_snd.snd))
  have sm : MeasurableSet (signedCollarBin.actionSet (a := a) (n := n) β b ε) :=
    measurableSet_Icc.preimage act.measurable
  refine ⟨measurable_const.indicator sm, 1, fun pq => ?_⟩
  change |(signedCollarBin.actionSet β b ε).indicator (fun _ : Y × Y => (1 : ℝ)) pq| ≤ 1
  by_cases hq : pq ∈ signedCollarBin.actionSet β b ε
  · simp [Set.indicator_of_mem hq]
  · simp [Set.indicator_of_notMem hq]

theorem signed_collar_bin_bounds (β b ε : ℝ) (p q : Leaf SUtwo a n × Leaf SUtwo a n) :
    0 ≤ signedCollarBin β b ε p q ∧ signedCollarBin β b ε p q ≤ 1 := by
  by_cases hq : (p,q) ∈ signedCollarBin.actionSet β b ε
  · simp [signedCollarBin, Set.indicator_of_mem hq]
  · simp [signedCollarBin, Set.indicator_of_notMem hq]

/-- A single signed return bin at both ends gives a reciprocal
action error at most its width in the exact Wilson action. -/
theorem strip_contact_same_bin {β b ε : ℝ} (p q x y : Leaf SUtwo a n × Leaf SUtwo a n)
    (l₁ : b ≤ β * stripContact p.1 p.2 q.1 q.2) (u₁ : β * stripContact p.1 p.2 q.1 q.2 ≤ b + ε)
    (l₂ : b ≤ β * stripContact x.1 x.2 y.1 y.2) (u₂ : β * stripContact x.1 x.2 y.1 y.2 ≤ b + ε) :
    |β * (stripContact p.1 p.2 q.1 q.2 + stripContact y.1 y.2 x.2 x.1)| ≤ ε := by
  rw [strip_contact_reverse_outer, ← sub_eq_add_neg,mul_sub,abs_le]
  constructor <;> linarith only [l₁,u₁,l₂,u₂]

/-- Every nonzero same-bin mark contributes to the reciprocal
collar event of the corresponding action tolerance. -/
theorem strip_contact_of_signed_bins {β b ε : ℝ} {p q x y : Leaf SUtwo a n × Leaf SUtwo a n}
    (left : signedCollarBin β b ε p q ≠ 0) (right : signedCollarBin β b ε x y ≠ 0) :
    |β * (stripContact p.1 p.2 q.1 q.2 + stripContact y.1 y.2 x.2 x.1)| ≤ ε := by
  have mem {u v : Leaf SUtwo a n × Leaf SUtwo a n}
      (h : signedCollarBin β b ε u v ≠ 0) : (u,v) ∈ signedCollarBin.actionSet β b ε := by
    by_contra hm
    exact h (Set.indicator_of_notMem hm _)
  exact strip_contact_same_bin p q x y (mem left).1 (mem left).2 (mem right).1 (mem right).2

/-- The two reciprocal collar fractions live on an actual pinned
history. The intervening transitions keep their original weights. -/
def wilsonPinnedCollarCylinder {N : ℕ} (β : ℝ) (entry exit : WilsonSlicePair a n × WilsonSlicePair a n → ℝ)
    (p : WilsonSlicePair a n) (q : Fin (N+2) → WilsonSlicePair a n) : ℝ :=
  wilsonHistoryDensity (wilsonDirectPairRow β) p q *
    (entry (p,q 0) * exit (wilsonHistoryFinalPair p q))

set_option maxHeartbeats 550000 in
/-- A paid local collar gives a quadratic lower bound on the
corresponding cylinder of native two-history paths at every even
interior separation. -/
theorem wilson_pinned_collar_cylinder_recurrence {β : ℝ} (hβ : 0 ≤ β)
    (mark : WilsonSlicePair a n → WilsonSlicePair a n → ℝ)
    (bm : BM (Function.uncurry mark))
    (m0 : ∀ x y, 0 ≤ mark x y) (m1 : ∀ x y, mark x y ≤ 1) (m : ℕ) :
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let c := commonOuterCollar ν D h Prod.swap mark
    let near := fun p : WilsonSlicePair a n × WilsonSlicePair a n =>
      c p.1 p.2 / wilsonDirectPairRow β p.1 p.2
    let far := fun p : WilsonSlicePair a n × WilsonSlicePair a n =>
      twistedCollar h Prod.swap c p.1 p.2 / wilsonDirectPairRow β p.1 p.2
    BM near ∧ BM far ∧ (∀ p, 0 ≤ near p ∧ near p ≤ 1 ∧ 0 ≤ far p ∧ far p ≤ 1) ∧
    (vac ν h (collarReturnProfile ν h c))^2 ≤
      vac ν h (fun p => ∫ q : Fin (2*m+2) → WilsonSlicePair a n,
        wilsonPinnedCollarCylinder β near far p q ∂(Measure.pi fun _ => ν)) := by
  intro μ ν D h c near far
  let J := wilsonDirectPairRow (a := a) (n := n) β
  let P := ratio ν D h
  have G₀ := temporal_kernel_ground (a := a) (n := n) hβ
  have G := collar_pair_ground G₀
  have hk := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  have row (x y : WilsonSlicePair a n) : rowDensity ν D h x y = J x y := by
    unfold J wilsonDirectPairRow
    simp_rw [temporal_row_ground_density]
    exact collar_pair_row G₀ x y
  have row0 (x y : WilsonSlicePair a n) : 0 < J x y := by
    rw [← row]
    unfold rowDensity
    exact div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (G.weight.pos _))
      (hk.op_pos G.weight x)
  have dB := direct_pair_row_bm (a := a) (n := n) hβ
  have cB : BM (Function.uncurry c) :=
    G.common_outer_collar_bm hk Prod.swap (measurable_snd.prodMk measurable_fst) bm
  have cb (x y) := G.common_outer_collar_bounds hk Prod.swap m0 m1 x y
  have recurrence := wilson_twisted_collar_recurrence hβ mark bm m0 m1 m
  dsimp only at recurrence
  have nr (p) : 0 ≤ near p ∧ near p ≤ 1 := by
    exact ⟨div_nonneg (cb _ _).1 (row0 _ _).le,
      (div_le_one (row0 _ _)).mpr ((cb _ _).2.1.trans_eq (row _ _))⟩
  have fr (p) : 0 ≤ far p ∧ far p ≤ 1 := by
    exact ⟨div_nonneg (recurrence.1 _ _).1 (row0 _ _).le,
      (div_le_one (row0 _ _)).mpr (recurrence.1 _ _).2⟩
  have nb : BM near := by
    refine ⟨cB.1.div dB.1, 1, fun p => ?_⟩
    rw [abs_of_nonneg (nr p).1]
    exact (nr p).2
  have fb : BM far := by
    let Y := WilsonSlicePair a n
    have mm : Measurable (fun p : Y × Y => (p.2.swap,p.1)) :=
      (measurable_swap.comp measurable_snd).prodMk measurable_fst
    have meas_c : Measurable (Function.uncurry c ∘ (fun p : Y × Y => (p.2.swap,p.1))) :=
      cB.1.comp mm
    have fm : Measurable (fun p : Y × Y => twistedCollar h Prod.swap c p.1 p.2) :=
      ((G.sq_bm.1.comp measurable_snd).mul meas_c).div (G.sq_bm.1.comp measurable_fst)
    refine ⟨fm.div dB.1, 1, fun p => ?_⟩
    rw [abs_of_nonneg (fr p).1]
    exact (fr p).2
  have ne (x y : WilsonSlicePair a n) : J x y * near (x,y) = c x y := by
    change J x y * (c x y / J x y) = _
    field_simp [(row0 x y).ne']
  have fe (x y : WilsonSlicePair a n) : J x y * far (x,y) = twistedCollar h Prod.swap c x y := by
    change J x y * (twistedCollar h Prod.swap c x y / J x y) = _
    field_simp [(row0 x y).ne']
  have op : (fun (g : WilsonSlicePair a n → ℝ) z => ∫ y, J z y * g y ∂ν) = P := by
    funext g z
    simp_rw [← row]
    exact integral_rowDensity_mul _ _ _
  have exactPath (p : WilsonSlicePair a n) :
      (∫ q : Fin (2*m+2) → WilsonSlicePair a n, wilsonPinnedCollarCylinder β near far p q
        ∂(Measure.pi fun _ => ν)) =
        ∫ y, c p y * (P^[2*m]) (fun z => ∫ w, twistedCollar h Prod.swap c z w ∂ν) y ∂ν := by
    unfold wilsonPinnedCollarCylinder
    rw [wilson_history_two_collar_integral ν J dB near far nb fb, op]
    simp_rw [ne,fe]
  refine ⟨nb,fb,fun p => ⟨(nr p).1,(nr p).2,(fr p).1,(fr p).2⟩,?_⟩
  simp_rw [exactPath]
  exact recurrence.2


set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On the native stationary ensemble of pinned histories, a local
signed return bin charges every even separation. Previous deletions
may depend on the entire path. Their total mass is the only penalty
in transferring the recurrent cut to the surviving law. -/
private theorem wilson_marked_pinned_cylinder {β b ε : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (mark : WilsonSlicePair a n → WilsonSlicePair a n → ℝ)
    (mb : BM (Function.uncurry mark))
    (m0 : ∀ p q, 0 ≤ mark p q) (m1 : ∀ p q, mark p q ≤ 1)
    (bounded : ∀ p q, mark p q ≠ 0 →
      β * stripContact p.1 p.2 q.1 q.2 ∈ Set.Icc b (b+ε)) :
    let Y := WilsonSlicePair a n
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let ρ := wilsonVacuumLaw ν h
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let c := commonOuterCollar ν D h Prod.swap mark
    let T := fun z : Y × (Fin (2*m+2) → Y) =>
      (z.1, exchangePinnedHistory (pinnedTimeStrip 0 (Fin.last (2*m+1))) z.2)
    let d := fun z : Y × (Fin (2*m+2) → Y) =>
      wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    ∃ B : Y × (Fin (2*m+2) → Y) → ℝ, BM B ∧
      (∀ z, 0 ≤ B z ∧ B z ≤ d z * mark z.1 (z.2 0)) ∧
      (∀ z, B z ≠ 0 → Real.exp (-ε)*d z ≤ d (T z)) ∧
      (vac ν h (collarReturnProfile ν h c))^2 ≤ ∫ z, B z ∂pathLaw := by
  intro Y μ ν D h ρ path pathLaw c T d
  let near := fun p : Y × Y => c p.1 p.2 / wilsonDirectPairRow β p.1 p.2
  let far := fun p : Y × Y => twistedCollar h Prod.swap c p.1 p.2 / wilsonDirectPairRow β p.1 p.2
  let B := fun z : Y × (Fin (2*m+2) → Y) => wilsonPinnedCollarCylinder β near far z.1 z.2
  have G := collar_pair_ground (temporal_kernel_ground (a := a) (n := n) hβ)
  let : IsProbabilityMeasure ρ := G.wilson_vacuum_probability
  have ⟨nb,fb,range,recurrence⟩ := wilson_pinned_collar_cylinder_recurrence
    hβ mark mb m0 m1 m
  have ground := temporal_kernel_ground (a := a) (n := n) hβ
  have kh := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  have row (x y : Y) : rowDensity ν D h x y = wilsonDirectPairRow β x y := by
    unfold wilsonDirectPairRow
    simp_rw [temporal_row_ground_density]
    exact collar_pair_row ground x y
  have near_le (x y : Y) : near (x,y) ≤ mark x y := by
    have pos : 0 < rowDensity ν D h x y := by
      unfold rowDensity
      exact div_pos (mul_pos (kh.pos.trans_le (kh.low x y)) (G.weight.pos y))
        (kh.op_pos G.weight x)
    change c x y / wilsonDirectPairRow β x y ≤ mark x y
    rw [← row, div_le_iff₀ pos]
    unfold c commonOuterCollar
    rw [mul_comm (mark x y)]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (m0 x y)
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) _
  have node (i : Fin (2*m+3)) :
      Measurable (fun z : Y × (Fin (2*m+2) → Y) =>
        Fin.cons (α := fun _ => Y) z.1 z.2 i) := by
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  have bb : BM B := db.mul
    ((Replica.bm_comp nb (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul
      (Replica.bm_comp fb ((node (Fin.last (2*m+1)).castSucc).prodMk (node (Fin.last (2*m+2))))))
  have rge (z : Y × (Fin (2*m+2) → Y)) :
      0 ≤ B z ∧ B z ≤ d z * mark z.1 (z.2 0) := by
    have nr := range (z.1,z.2 0)
    have fr := range (wilsonHistoryFinalPair z.1 z.2)
    have d0 : 0 ≤ d z := direct_path_nonneg hβ z.1 z.2
    change 0 ≤ d z * (near (z.1,z.2 0) * far (wilsonHistoryFinalPair z.1 z.2)) ∧ _
    exact ⟨mul_nonneg d0 (mul_nonneg nr.1 fr.2.2.1),
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right nr.1 fr.2.2.2).trans (near_le _ _)) d0⟩
  have Bmean : (vac ν h (collarReturnProfile ν h c))^2 ≤ ∫ z, B z ∂pathLaw := by
    obtain ⟨C,hC⟩ := bb.2
    have rhs : BM (fun p => ∫ q, B (p,q) ∂path) := by
      refine ⟨bb.1.stronglyMeasurable.integral_prod_right'.measurable, C, fun p => ?_⟩
      have hbound : ∀ᵐ q ∂path, ‖B (p,q)‖ ≤ C := Eventually.of_forall fun q => by
        simpa only [Real.norm_eq_abs] using hC (p,q)
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbound
    change _ ≤ ∫ z, B z ∂ρ.prod path
    rw [integral_prod _ (bb.int (μ := ρ.prod path)), G.wilson_vacuum_integral rhs]
    exact recurrence
  have paid (z : Y × (Fin (2*m+2) → Y)) (hz : B z ≠ 0) :
      Real.exp (-ε)*d z ≤ d (T z) := by
    let x := z.1
    let q := z.2
    let y := q 0
    let tail := wilsonHistoryFinalPair x q
    have factor : d z * (near (x,y) * far tail) ≠ 0 := hz
    have nonzeroNear : near (x,y) ≠ 0 := fun h => factor (by rw [h,zero_mul,mul_zero])
    have nonzeroFar : far tail ≠ 0 := fun h => factor (by rw [h,mul_zero,mul_zero])
    have a : mark x y ≠ 0 := fun hz => nonzeroNear (by
      change c x y / wilsonDirectPairRow β x y = 0
      simp [c, commonOuterCollar, hz])
    have b' : mark tail.2.swap tail.1 ≠ 0 := fun hz => nonzeroFar (by
      change twistedCollar h Prod.swap c tail.1 tail.2 / wilsonDirectPairRow β tail.1 tail.2 = 0
      simp [c, twistedCollar, commonOuterCollar, hz])
    have h₁ := bounded _ _ a
    have h₂ := bounded _ _ b'
    have cap := (le_abs_self _).trans
      (strip_contact_same_bin x y tail.2.swap tail.1 h₁.1 h₁.2 h₂.1 h₂.2)
    have e : pinnedTimeStripAction β x q 0 (Fin.last (2*m+1)) ≤ ε := by
      change β * (stripContact x.1 x.2 y.1 y.2 +
        stripContact tail.1.1 tail.1.2 tail.2.1 tail.2.2) ≤ ε
      simpa only [Prod.swap, Prod.fst, Prod.snd] using cap
    have ht : (0 : Fin (2*m+2)) < Fin.last (2*m+1) := by
      change 0 < 2*m+1
      omega
    change _ ≤ wilsonHistoryDensity (wilsonDirectPairRow β) x
      (exchangePinnedHistory (pinnedTimeStrip 0 (Fin.last (2*m+1))) q)
    rw [pinned_time_strip_density_exchange β x q ht]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg e)) (direct_path_nonneg hβ x q)
  exact ⟨B, bb, rge, paid, Bmean⟩


set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The complete finite return cover contributes to one match
before previous deletions are charged. Mark weights may form a
fractional partition, with no repeated charge at a shared boundary
of the action intervals. -/
theorem wilson_recurrent_pinned_classes_after_removal {ι : Type*} {β ε : ℝ}
    (hβ : 0 ≤ β) (ε0 : 0 ≤ ε) (m : ℕ) (S : Finset ι) (hne : S.Nonempty)
    (b : ι → ℝ) (mark : ι → WilsonSlicePair a n → WilsonSlicePair a n → ℝ)
    (mb : ∀ i ∈ S, BM (Function.uncurry (mark i)))
    (m0 : ∀ i ∈ S, ∀ p q, 0 ≤ mark i p q)
    (m1 : ∀ i ∈ S, ∀ p q, mark i p q ≤ 1)
    (partition : ∀ p q, ∑ i ∈ S, mark i p q ≤ 1)
    (bounded : ∀ i ∈ S, ∀ p q, mark i p q ≠ 0 →
      β * stripContact p.1 p.2 q.1 q.2 ∈ Set.Icc (b i) (b i+ε)) :
    let Y := WilsonSlicePair a n
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let ρ := wilsonVacuumLaw ν h
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let c := fun i => commonOuterCollar ν D h Prod.swap (mark i)
    let T := fun z : Y × (Fin (2*m+2) → Y) =>
      (z.1, exchangePinnedHistory (pinnedTimeStrip 0 (Fin.last (2*m+1))) z.2)
    let d := fun z : Y × (Fin (2*m+2) → Y) =>
      wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    ∀ r : Y × (Fin (2*m+2) → Y) → ℝ, BM r → (∀ z, 0 ≤ r z) → (∀ z, r z ≤ d z) →
      Real.exp (-ε) * ((∑ i ∈ S, vac ν h (collarReturnProfile ν h (c i)))^2 / S.card) ≤
        (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw := by
  classical
  intro Y μ ν D h ρ path pathLaw c T d r rb r0 sub
  have G := collar_pair_ground (temporal_kernel_ground (a := a) (n := n) hβ)
  let : IsProbabilityMeasure ρ := G.wilson_vacuum_probability
  let mass := fun i => vac ν h (collarReturnProfile ν h (c i))
  have each (i : ι) (hi : i ∈ S) := wilson_marked_pinned_cylinder hβ m (mark i)
    (mb i hi) (m0 i hi) (m1 i hi) (bounded i hi)
  choose! B Bb Br Bpaid Bmass using each
  let F := fun z => ∑ i ∈ S, B i z
  let E := {z | F z ≠ 0}
  have db : BM d := history_density_joint_bm _ (direct_pair_row_bm hβ) _
  have rge (z : Y × (Fin (2*m+2) → Y)) : 0 ≤ F z ∧ F z ≤ d z := by
    have d0 : 0 ≤ d z := direct_path_nonneg hβ z.1 z.2
    refine ⟨Finset.sum_nonneg fun i hi => (Br i hi z).1, ?_⟩
    calc
      _ ≤ ∑ i ∈ S, d z * mark i z.1 (z.2 0) := Finset.sum_le_sum fun i hi => (Br i hi z).2
      _ = d z * ∑ i ∈ S, mark i z.1 (z.2 0) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_right d0 (partition _ _)
  have fb : BM F := by
    obtain ⟨C,hC⟩ := db.2
    refine ⟨Finset.measurable_sum _ (fun i hi => (Bb i hi).1), C, fun z => ?_⟩
    rw [abs_of_nonneg (rge z).1]
    exact (rge z).2.trans ((le_abs_self _).trans (hC z))
  have mass_sum : (∑ i ∈ S, mass i)^2 / S.card ≤ ∫ z, F z ∂pathLaw := by
    have pos : 0 < (S.card : ℝ) := by exact_mod_cast hne.card_pos
    apply (div_le_iff₀ pos).2
    unfold F
    rw [integral_finsetSum _ (fun i hi => (Bb i hi).int), mul_comm _ (S.card : ℝ)]
    exact (sq_sum_le_card_mul_sum_sq (s := S) (f := mass)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => Bmass i hi) pos.le)
  have event : MeasurableSet E := fb.1 (measurableSet_singleton 0).compl
  have paid (z) (hz : z ∈ E) : Real.exp (-ε)*d z ≤ d (T z) := by
    by_contra h
    have each0 (i) (hi : i ∈ S) : B i z = 0 := by
      by_contra ne
      exact h (Bpaid i hi z ne)
    exact hz (Finset.sum_eq_zero each0)
  have pres : MeasurePreserving T pathLaw pathLaw :=
    (MeasurePreserving.id ρ).prod (exchangePinnedHistory_preserving (pinnedTimeStrip 0 (Fin.last (2*m+1))))
  have pay := retained_strip_match_after_removal pres event db rb r0 sub
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε0)) paid
  have fe : (∫ z, F z ∂pathLaw) ≤ ∫ z in E, d z ∂pathLaw := by
    rw [← integral_indicator event]
    exact integral_mono (μ := pathLaw) fb.int (db.int.indicator event) (fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact (rge z).2
      · rw [Set.indicator_of_notMem hz]
        exact not_ne_iff.mp hz |>.le)
  have minB : BM (fun z => min (r z) (r (T z))) := by
    obtain ⟨C,hC⟩ := rb.2
    refine ⟨rb.1.min (rb.1.comp pres.measurable), C, fun z => ?_⟩
    change |min (r z) (r (T z))| ≤ C
    rw [abs_of_nonneg (le_min (r0 z) (r0 (T z)))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC z))
  exact ((mul_le_mul_of_nonneg_left (mass_sum.trans fe) (Real.exp_pos _).le).trans pay).trans
    (add_le_add (setIntegral_le_integral (s := E) (μ := pathLaw) minB.int
      (Eventually.of_forall fun z => le_min (r0 z) (r0 (T z)))) le_rfl)


/-- Half-open bins give unique class ownership, including on the
interfaces. The extra final bin may own the rightmost endpoint. -/
def boundedSignedCollarBin (β B ε : ℝ) (i : ℕ)
    (x y : WilsonSlicePair a n) : ℝ :=
  let A := β * stripContact x.1 x.2 y.1 y.2
  if |A| ≤ B ∧ A ∈ Set.Ico (-B+i*ε) (-B+(i+1)*ε) then 1 else 0

theorem bounded_signed_collar_bin_bm (β B ε : ℝ) (i : ℕ) :
    BM (Function.uncurry (boundedSignedCollarBin (a := a) (n := n) β B ε i)) := by
  let Y := WilsonSlicePair a n
  let A := fun p : Y × Y => β * stripContact p.1.1 p.1.2 p.2.1 p.2.2
  have liftc (e : Tile a n) : Continuous (fun X : Leaf SUtwo a n =>
      (Orient.lift (X e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  have act : Continuous A := by
    unfold A
    apply continuous_const.mul
    unfold stripContact
    exact continuous_finsetSum _ fun e _ =>
      (((liftc e).comp continuous_fst.fst).sub ((liftc e).comp continuous_fst.snd)).inner
        (((liftc e).comp continuous_snd.fst).sub ((liftc e).comp continuous_snd.snd))
  let S : Set (Y × Y) := {p | |A p| ≤ B ∧ A p ∈ Set.Ico (-B+i*ε) (-B+(i+1)*ε)}
  have sm : MeasurableSet S :=
    (measurableSet_le act.abs.measurable measurable_const).inter (measurableSet_Ico.preimage act.measurable)
  have eq : Function.uncurry (boundedSignedCollarBin β B ε i) =
      S.indicator (fun _ => (1:ℝ)) := by
    funext p
    change (if p ∈ S then 1 else 0) = S.indicator (fun _ => (1:ℝ)) p
    by_cases hp : p ∈ S <;> simp [hp,Set.indicator_of_mem,Set.indicator_of_notMem]
  rw [eq]
  refine ⟨measurable_const.indicator sm, 1, fun p => ?_⟩
  by_cases hp : p ∈ S <;> simp [hp,Set.indicator_of_mem,Set.indicator_of_notMem]

private theorem bounded_signed_collar_bin_unit (β B ε : ℝ) (i : ℕ)
    (x y : WilsonSlicePair a n) :
    0 ≤ boundedSignedCollarBin β B ε i x y ∧ boundedSignedCollarBin β B ε i x y ≤ 1 := by
  dsimp only [boundedSignedCollarBin]
  split_ifs <;> norm_num

private theorem bounded_signed_collar_bin_support {β B ε : ℝ} {i : ℕ}
    {x y : WilsonSlicePair a n} (nonzero : boundedSignedCollarBin β B ε i x y ≠ 0) :
    β * stripContact x.1 x.2 y.1 y.2 ∈ Set.Icc (-B+i*ε) (-B+i*ε+ε) := by
  let v := β * stripContact x.1 x.2 y.1 y.2
  have eq : |v| ≤ B ∧ v ∈ Set.Ico (-B+i*ε) (-B+(i+1)*ε) := by
    by_contra h
    apply nonzero
    unfold boundedSignedCollarBin
    exact if_neg h
  exact ⟨eq.2.1, eq.2.2.le.trans_eq (by ring)⟩

/-- The selected bins partition exactly the bounded part of the
actual signed action. The count depends on the action scale and
resolution, rather than the number of links in the cut. -/
theorem bounded_signed_collar_bin_partition {ε : ℝ} (ε0 : 0 < ε)
    (β B : ℝ) (N : ℕ) (cover : 2*B ≤ (N:ℝ)*ε) (x y : WilsonSlicePair a n) :
    (∑ i ∈ Finset.range (N+1), boundedSignedCollarBin β B ε i x y) =
      if |β * stripContact x.1 x.2 y.1 y.2| ≤ B then 1 else 0 := by
  classical
  let v := β * stripContact x.1 x.2 y.1 y.2
  by_cases hv : |v| ≤ B
  · rw [if_pos hv]
    let i := ⌊(v+B)/ε⌋₊
    have low : 0 ≤ (v+B)/ε := div_nonneg (by linarith only [(abs_le.mp hv).1]) ε0.le
    have hi : i ≤ N := Nat.floor_le_of_le ((div_le_iff₀ ε0).2 (by linarith only [(abs_le.mp hv).2, cover]))
    have lower : -B + (i:ℝ)*ε ≤ v := by
      have h := (le_div_iff₀ ε0).1 (Nat.floor_le low)
      linarith only [h]
    have upper : v < -B + ((i:ℝ)+1)*ε := by
      have h := (div_lt_iff₀ ε0).1 (Nat.lt_floor_add_one ((v+B)/ε))
      linarith only [h]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
    · exact if_pos (show |v| ≤ B ∧ v ∈ Set.Ico (-B+(i:ℝ)*ε) (-B+((i:ℝ)+1)*ε) from
        ⟨hv,lower,upper⟩)
    · intro j _ ne
      unfold boundedSignedCollarBin
      apply if_neg
      intro h
      change |v| ≤ B ∧ v ∈ Set.Ico (-B+(j:ℝ)*ε) (-B+((j:ℝ)+1)*ε) at h
      rcases lt_or_gt_of_ne ne with lt | lt
      · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt lt
        linarith only [h.2.2, lower, mul_le_mul_of_nonneg_right le ε0.le]
      · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt lt
        linarith only [h.2.1, upper, mul_le_mul_of_nonneg_right le ε0.le]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hv h.1)

/-- Native bounded-action collar mass. Summing a fractional
partition of the mark gives this mass without a counting penalty. -/
def wilsonBoundedCollarMass (β B : ℝ) (a : Axis) (n : Side) : ℝ :=
  let μ := trans n SUtwo a
  let ν := μ.prod μ
  let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
  let h := collarPairGround (top μ (heatR a β))
  let mark := fun (x y : WilsonSlicePair a n) =>
    if |β * stripContact x.1 x.2 y.1 y.2| ≤ B then (1:ℝ) else 0
  vac ν h (collarReturnProfile ν h (commonOuterCollar ν D h Prod.swap mark))


/-- Read the stationary mass of a collar as a joint integral over its
actual outer and inner members. -/
theorem Doeblin.Ground.paired_collar_mass_integral {X : Type*}
    [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (G₀ : Ground μ k l h) (hk : Bounds k δ)
    (mark : (X × X) → (X × X) → ℝ) (mb : BM (Function.uncurry mark)) :
    let ν := μ.prod μ
    let H := collarPairGround h
    let c := commonOuterCollar ν (collarPairKernel k) H Prod.swap mark
    vac ν H (collarReturnProfile ν H c) =
      (∫ p : (X × X) × (X × X), H p.1^2 * c p.1 p.2 ∂ν.prod ν) /
      ∫ x, H x^2 ∂ν := by
  intro ν h c
  let kp := collar_pair_bounds hk
  let G := collar_pair_ground G₀
  have cb : BM (Function.uncurry c) :=
    G.common_outer_collar_bm kp Prod.swap measurable_swap mb
  have joint : BM (fun p : (X × X) × (X × X) => h p.1^2 * c p.1 p.2) :=
    (Replica.bm_comp G.sq_bm measurable_fst).mul cb
  unfold vac
  congr 1
  have e (y) : h y^2 * collarReturnProfile ν h c y = ∫ x, h x^2 * c x y ∂ν := by
    unfold collarReturnProfile
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 (G.weight.pos y).ne')]
  simp_rw [e]
  rw [integral_integral_swap (f := fun y x => h x^2 * c x y) (joint.int (μ := ν.prod ν)).swap]
  exact (integral_prod _ (joint.int (μ := ν.prod ν))).symm

/-- Read a collar mass as an integral on its full two-slice record. -/
private theorem wilson_collar_mass_integral {β : ℝ} (hβ : 0 ≤ β)
    (mark : WilsonSlicePair a n → WilsonSlicePair a n → ℝ) (mb : BM (Function.uncurry mark)) :
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let c := commonOuterCollar ν D h Prod.swap mark
    vac ν h (collarReturnProfile ν h c) =
      (∫ p : WilsonSlicePair a n × WilsonSlicePair a n, h p.1^2 * c p.1 p.2 ∂ν.prod ν) /
      ∫ x, h x^2 ∂ν :=
  (temporal_kernel_ground (a := a) (n := n) hβ).paired_collar_mass_integral
    (temporal_kernel_bounds hβ) mark mb

/-- The complete common weight of a native Wilson collar, before
discarding the action tails. -/
def wilsonTotalCollarMass (β : ℝ) (a : Axis) (n : Side) : ℝ :=
  let μ := trans n SUtwo a
  let ν := μ.prod μ
  let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
  let h := collarPairGround (top μ (heatR a β))
  vac ν h (collarReturnProfile ν h (commonOuterCollar ν D h Prod.swap (fun _ _ => 1)))

private theorem wilson_collar_action_continuous (β : ℝ) :
    Continuous (fun p : WilsonSlicePair a n × WilsonSlicePair a n =>
      β * stripContact p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Y := WilsonSlicePair a n
  have L (e : Tile a n) : Continuous (fun X : Leaf SUtwo a n =>
      (Orient.lift (X e) : ℍ[ℝ])) :=
    (continuous_subtype_val.comp Orient.lift_cont).comp (continuous_apply e)
  apply continuous_const.mul
  unfold stripContact
  exact continuous_finsetSum _ fun e _ =>
    (((L e).comp continuous_fst.fst).sub ((L e).comp continuous_fst.snd)).inner
      (((L e).comp continuous_snd.fst).sub ((L e).comp continuous_snd.snd))

private theorem wilson_bounded_collar_mark_bm (β B : ℝ) :
    BM (Function.uncurry (fun (x y : WilsonSlicePair a n) =>
      if |β * stripContact x.1 x.2 y.1 y.2| ≤ B then (1:ℝ) else 0)) := by
  let S : Set (WilsonSlicePair a n × WilsonSlicePair a n) :=
    {p | |β * stripContact p.1.1 p.1.2 p.2.1 p.2.2| ≤ B}
  have sm : MeasurableSet S :=
    measurableSet_le (wilson_collar_action_continuous β).abs.measurable measurable_const
  have eq : Function.uncurry (fun (x y : WilsonSlicePair a n) =>
      if |β * stripContact x.1 x.2 y.1 y.2| ≤ B then (1:ℝ) else 0) =
      S.indicator (fun _ => (1:ℝ)) := by
    funext p
    change (if p ∈ S then 1 else 0) = S.indicator (fun _ => (1:ℝ)) p
    by_cases hp : p ∈ S <;> simp [hp,Set.indicator_of_mem,Set.indicator_of_notMem]
  rw [eq]
  refine ⟨measurable_const.indicator sm, 1, fun p => ?_⟩
  by_cases hp : p ∈ S <;> simp [hp,Set.indicator_of_mem,Set.indicator_of_notMem]

private theorem common_action_tail_integral {Y : Type*} [Nonempty Y] [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {p q A : Y → ℝ} {B : ℝ}
    (pb : BM p) (qb : BM q) (p0 : ∀ x, 0 ≤ p x) (q0 : ∀ x, 0 ≤ q x)
    (ratio : ∀ x, q x = Real.exp (-A x) * p x)
    (mb : BM (fun x => if |A x| ≤ B then (1:ℝ) else 0)) :
    (∫ x, min (p x) (q x) ∂μ) ≤
      (∫ x, min (p x) (q x) * (if |A x| ≤ B then 1 else 0) ∂μ) +
        Real.exp (-B) * ((∫ x, p x ∂μ) + ∫ x, q x ∂μ) := by
  let C := fun x => min (p x) (q x)
  let mark := fun x => if |A x| ≤ B then (1:ℝ) else 0
  have cb : BM C := by
    obtain ⟨V,hV⟩ := pb.2
    refine ⟨pb.1.min qb.1,V,fun x => ?_⟩
    change |min (p x) (q x)| ≤ V
    rw [abs_of_nonneg (le_min (p0 _) (q0 _))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hV x))
  have sumB : BM (fun x => p x+q x) := by
    simpa only [neg_one_mul, sub_neg_eq_add] using pb.sub ((BM.const (-1:ℝ)).mul qb)
  have point (x) : C x ≤ C x * mark x + Real.exp (-B)*(p x+q x) := by
    by_cases hx : |A x| ≤ B
    · dsimp only [mark]
      rw [if_pos hx, mul_one]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (add_nonneg (p0 x) (q0 x)))
    · dsimp only [mark]
      rw [if_neg hx, mul_zero, zero_add]
      rcases le_total 0 (A x) with sign | sign
      · rw [abs_of_nonneg sign] at hx
        have e : Real.exp (-A x) ≤ Real.exp (-B) :=
          Real.exp_le_exp.mpr (neg_le_neg (le_of_lt (lt_of_not_ge hx)))
        calc
          C x ≤ q x := min_le_right _ _
          _ = Real.exp (-A x)*p x := ratio x
          _ ≤ Real.exp (-B)*p x := mul_le_mul_of_nonneg_right e (p0 x)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (q0 x)) (Real.exp_pos _).le
      · rw [abs_of_nonpos sign] at hx
        have e : Real.exp (A x) ≤ Real.exp (-B) :=
          Real.exp_le_exp.mpr (by linarith only [lt_of_not_ge hx])
        have eq : Real.exp (A x)*q x = p x := by
          rw [ratio, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        calc
          C x ≤ p x := min_le_left _ _
          _ = Real.exp (A x)*q x := eq.symm
          _ ≤ Real.exp (-B)*q x := mul_le_mul_of_nonneg_right e (q0 x)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (p0 x)) (Real.exp_pos _).le
  have cI : Integrable (fun x => C x * mark x) μ := (cb.mul mb).int
  have sI : Integrable (fun x => Real.exp (-B)*(p x+q x)) μ := sumB.int.const_mul _
  have h := integral_mono (μ := μ) cb.int (cI.add sI) point
  change (∫ x, C x ∂μ) ≤ ∫ x, C x * mark x + Real.exp (-B)*(p x+q x) ∂μ at h
  rwa [integral_add (f := fun x => C x * mark x) (g := fun x => Real.exp (-B)*(p x+q x))
    cI sI, integral_const_mul, integral_add pb.int qb.int] at h

set_option maxHeartbeats 1000000 in
/-- The tails of the signed action cost exponentially little under
the actual common collar law. The two orientations each have total
mass one, even when the untruncated action is large. -/
theorem wilson_common_collar_action_tail {β : ℝ} (hβ : 0 ≤ β) (B : ℝ) :
    wilsonTotalCollarMass β a n ≤ wilsonBoundedCollarMass β B a n + 2*Real.exp (-B) := by
  let Y := WilsonSlicePair a n
  let μ := trans n SUtwo a
  let ν := μ.prod μ
  let D := collarPairKernel (fun (X Y : Leaf SUtwo a n) => Slice.weight a β X Y 1)
  let h := collarPairGround (top μ (heatR a β))
  let Z := ∫ x, h x^2 ∂ν
  let J := wilsonDirectPairRow (a := a) (n := n) β
  let A := fun p : Y × Y => β * stripContact p.1.1 p.1.2 p.2.1 p.2.2
  let mark := fun (x y : Y) => if |A (x,y)| ≤ B then (1:ℝ) else 0
  let p₀ := fun p : Y × Y => h p.1^2 * J p.1 p.2
  let p₁ := fun p : Y × Y => h p.1^2 * J p.1.swap p.2
  let C := fun p : Y × Y => min (p₀ p) (p₁ p)
  let G₀ := temporal_kernel_ground (a := a) (n := n) hβ
  let G := collar_pair_ground G₀
  have hk := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  have zp : 0 < Z := G.sq_int_pos
  have row (x y : Y) : J x y = rowDensity ν D h x y := by
    unfold J wilsonDirectPairRow
    simp_rw [temporal_row_ground_density]
    exact (collar_pair_row G₀ x y).symm
  have j0 (x y : Y) : 0 ≤ J x y := by
    rw [row]
    exact hk.rowDensity_nonneg G.weight _ _
  have p0 (p : Y × Y) : 0 ≤ p₀ p := mul_nonneg (sq_nonneg _) (j0 _ _)
  have p1 (p : Y × Y) : 0 ≤ p₁ p := mul_nonneg (sq_nonneg _) (j0 _ _)
  have db : BM (Function.uncurry J) := direct_pair_row_bm (a := a) (n := n) hβ
  let sw := fun p : Y × Y => (p.1.swap,p.2)
  have pres : MeasurePreserving sw (ν.prod ν) (ν.prod ν) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id ν)
  have hb : BM (fun p : Y × Y => h p.1^2) :=
    Replica.bm_comp (φ := (Prod.fst : Y × Y → Y)) G.sq_bm measurable_fst
  have sb : BM (fun p : Y × Y => Function.uncurry J (sw p)) :=
    Replica.bm_comp (φ := sw) db pres.measurable
  have p₀b : BM p₀ := hb.mul db
  have p₁b : BM p₁ := hb.mul sb
  have kB : BM (Function.uncurry mark) := wilson_bounded_collar_mark_bm β B
  have E0 : ∫ p, p₀ p ∂ν.prod ν = Z := by
    rw [integral_prod _ p₀b.int]
    change (∫ x, ∫ y, h x^2 * J x y ∂ν ∂ν) = Z
    have step (x : Y) : (∫ y, h x^2 * J x y ∂ν) = h x^2 := by
      rw [integral_const_mul]
      simp_rw [row]
      rw [hk.rowDensity_one G.weight x, mul_one]
    simp_rw [step]
    rfl
  have E1 : ∫ p, p₁ p ∂ν.prod ν = Z := by
    have e (p : Y × Y) : p₁ p = p₀ (sw p) := by
      unfold p₁ p₀ sw h collarPairGround
      dsimp only [Prod.swap, Prod.fst, Prod.snd]
      rw [mul_comm (top μ (heatR a β) p.1.2)]
    simp_rw [e]
    have hf : AEStronglyMeasurable p₀ ((ν.prod ν).map sw) := by
      rw [pres.map_eq]
      exact p₀b.1.aestronglyMeasurable
    rw [← integral_map pres.measurable.aemeasurable hf, pres.map_eq, E0]
  have ratio (p : Y × Y) : p₁ p = Real.exp (-A p) * p₀ p := by
    unfold p₁ p₀ A J wilsonDirectPairRow
    dsimp only [Prod.swap,Prod.fst,Prod.snd]
    rw [mul_comm (temporalRow β p.1.2 p.2.1), temporal_cross_cost]
    rw [neg_mul]
    ring
  have mass := common_action_tail_integral (μ := ν.prod ν) (B := B) p₀b p₁b p0 p1 ratio kB
  rw [E0,E1] at mass
  unfold wilsonTotalCollarMass wilsonBoundedCollarMass
  rw [wilson_collar_mass_integral hβ _ (BM.const 1), wilson_collar_mass_integral hβ _ kB]
  have e (mark' : Y → Y → ℝ) (p : Y × Y) :
      h p.1^2 * commonOuterCollar ν D h Prod.swap mark' p.1 p.2 = C p * mark' p.1 p.2 := by
    unfold commonOuterCollar C p₀ p₁
    simp_rw [← row]
    rw [← mul_min_of_nonneg _ _ (sq_nonneg (h p.1)), mul_assoc]
  change (∫ p : Y × Y, h p.1^2 * commonOuterCollar ν D h Prod.swap
      (fun _ _ => 1) p.1 p.2 ∂ν.prod ν) / Z ≤
    (∫ p : Y × Y, h p.1^2 * commonOuterCollar ν D h Prod.swap mark p.1 p.2 ∂ν.prod ν) / Z + _
  simp_rw [e, mul_one]
  apply (div_le_iff₀ zp).2
  rw [add_mul, div_mul_cancel₀ _ zp.ne']
  linarith only [mass]



set_option maxHeartbeats 1600000 in
/-- The total two-orientation collar mass outside a physical likelihood bin
has an exponential tail. The bound uses row normalization, independent
of the number of plaquettes. -/
theorem Doeblin.Ground.paired_collar_log_action_tail {X : Type*} [MeasurableSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (G₀ : Ground μ k l h) (hk₀ : Bounds k δ) (B : ℝ) :
    let Y := X × X
    let ν := μ.prod μ
    let D := collarPairKernel k
    let H := collarPairGround h
    let A := pairedRowLogAction (rowDensity μ k h)
    let mark := fun (x y : Y) => if |A x y| ≤ B then (1:ℝ) else 0
    let M := fun c => vac ν H (collarReturnProfile ν H (commonOuterCollar ν D H Prod.swap c))
    M (fun _ _ => 1) ≤ M mark + 2 * Real.exp (-B) := by
  intro Y ν D H act mark M
  let R := rowDensity μ k h
  let J := pairedRow R
  let A := Function.uncurry act
  let Z := ∫ x, H x^2 ∂ν
  let p₀ := fun p : Y × Y => H p.1^2 * J p.1 p.2
  let p₁ := fun p : Y × Y => H p.1^2 * J p.1.swap p.2
  let C := fun p : Y × Y => min (p₀ p) (p₁ p)
  let G := collar_pair_ground G₀
  let hk := collar_pair_bounds hk₀
  have zp : 0 < Z := G.sq_int_pos
  have rowEq : Function.uncurry (rowDensity ν D H) = Function.uncurry J :=
    funext fun p => collar_pair_row G₀ p.1 p.2
  have row (x y : Y) : J x y = rowDensity ν D H x y :=
    (collar_pair_row G₀ x y).symm
  have db : BM (Function.uncurry J) := rowEq ▸ G.row_joint_bm hk
  have swMeasurable : Measurable (fun p : Y × Y => (p.1.swap,p.2)) :=
    (measurable_swap.comp measurable_fst).prodMk measurable_snd
  have actionMeasurable : Measurable A :=
    (Real.measurable_log.comp db.1).sub (Real.measurable_log.comp (db.1.comp swMeasurable))
  dsimp only [M]
  have j0 (x y : Y) : 0 ≤ J x y := by
    rw [row]
    exact hk.rowDensity_nonneg G.weight _ _
  have p0 (p : Y × Y) : 0 ≤ p₀ p := mul_nonneg (sq_nonneg _) (j0 _ _)
  have p1 (p : Y × Y) : 0 ≤ p₁ p := mul_nonneg (sq_nonneg _) (j0 _ _)
  let sw := fun p : Y × Y => (p.1.swap,p.2)
  have pres : MeasurePreserving sw (ν.prod ν) (ν.prod ν) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id ν)
  have hb : BM (fun p : Y × Y => H p.1^2) :=
    Replica.bm_comp (φ := (Prod.fst : Y × Y → Y)) G.sq_bm measurable_fst
  have sb : BM (fun p : Y × Y => Function.uncurry J (sw p)) :=
    Replica.bm_comp (φ := sw) db pres.measurable
  have p₀b : BM p₀ := hb.mul db
  have p₁b : BM p₁ := hb.mul sb
  have kB : BM (Function.uncurry mark) := by
    let E := {p : Y × Y | |A p| ≤ B}
    have hm : MeasurableSet E := measurableSet_le actionMeasurable.abs measurable_const
    refine ⟨?_,1,?_⟩
    · have e : Function.uncurry mark = E.indicator (fun _ => (1:ℝ)) := by
        funext p
        change (if |A p| ≤ B then 1 else 0) = E.indicator (fun _ => (1:ℝ)) p
        by_cases hp : p ∈ E
        · rw [if_pos (show |A p| ≤ B from hp), Set.indicator_of_mem hp]
        · rw [if_neg (show ¬ |A p| ≤ B from hp), Set.indicator_of_notMem hp]
      rw [e]
      exact measurable_const.indicator hm
    · intro p
      change |(if |A p| ≤ B then (1:ℝ) else 0)| ≤ 1
      split_ifs <;> norm_num
  have E0 : ∫ p, p₀ p ∂ν.prod ν = Z := by
    rw [integral_prod _ p₀b.int]
    change (∫ x, ∫ y, H x^2 * J x y ∂ν ∂ν) = Z
    have step (x : Y) : (∫ y, H x^2 * J x y ∂ν) = H x^2 := by
      rw [integral_const_mul]
      simp_rw [row]
      rw [hk.rowDensity_one G.weight x, mul_one]
    simp_rw [step]
    rfl
  have E1 : ∫ p, p₁ p ∂ν.prod ν = Z := by
    have e (p : Y × Y) : p₁ p = p₀ (sw p) := by
      unfold p₁ p₀ sw H collarPairGround
      dsimp only [Prod.swap, Prod.fst, Prod.snd]
      rw [mul_comm (h p.1.2)]
    simp_rw [e]
    have hf : AEStronglyMeasurable p₀ ((ν.prod ν).map sw) := by
      rw [pres.map_eq]
      exact p₀b.1.aestronglyMeasurable
    rw [← integral_map pres.measurable.aemeasurable hf, pres.map_eq, E0]
  have ratio (p : Y × Y) : p₁ p = Real.exp (-A p) * p₀ p := by
    have pos (x y) : 0 < R x y := by
      unfold R rowDensity
      exact div_pos (mul_pos (hk₀.pos.trans_le (hk₀.low x y)) (G₀.weight.pos _))
        (hk₀.op_pos G₀.weight x)
    have cross : J p.1.swap p.2 = Real.exp (-A p) * J p.1 p.2 := by
      exact paired_row_cross_exp pos p.1 p.2
    unfold p₁ p₀
    rw [cross]
    ring
  have mass := common_action_tail_integral (μ := ν.prod ν) (B := B) p₀b p₁b p0 p1 ratio kB
  rw [E0,E1] at mass
  rw [G₀.paired_collar_mass_integral hk₀ _ (BM.const 1),
    G₀.paired_collar_mass_integral hk₀ _ kB]
  have e (mark' : Y → Y → ℝ) (p : Y × Y) :
      H p.1^2 * commonOuterCollar ν D H Prod.swap mark' p.1 p.2 = C p * mark' p.1 p.2 := by
    unfold commonOuterCollar C p₀ p₁
    simp_rw [← row]
    rw [← mul_min_of_nonneg _ _ (sq_nonneg (H p.1)), mul_assoc]
  change (∫ p : Y × Y, H p.1^2 * commonOuterCollar ν D H Prod.swap
      (fun _ _ => 1) p.1 p.2 ∂ν.prod ν) / Z ≤
    (∫ p : Y × Y, H p.1^2 * commonOuterCollar ν D H Prod.swap mark p.1 p.2 ∂ν.prod ν) / Z + _
  simp_rw [e, mul_one]
  apply (div_le_iff₀ zp).2
  rw [add_mul, div_mul_cancel₀ _ zp.ne']
  change (∫ p : Y × Y, C p ∂ν.prod ν) ≤
    (∫ p : Y × Y, C p * mark p.1 p.2 ∂ν.prod ν) + Real.exp (-B) * (Z + Z) at mass
  rw [show Real.exp (-B) * (Z + Z) = 2 * Real.exp (-B) * Z by ring] at mass
  exact mass


private theorem wilson_bounded_collar_mass_partition {β B ε : ℝ} (hβ : 0 ≤ β)
    (ε0 : 0 < ε) (N : ℕ) (cover : 2*B ≤ (N:ℝ)*ε) :
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let c := fun i => commonOuterCollar ν D h Prod.swap (boundedSignedCollarBin β B ε i)
    (∑ i ∈ Finset.range (N+1), vac ν h (collarReturnProfile ν h (c i))) =
      wilsonBoundedCollarMass β B a n := by
  intro μ ν D h c
  let Y := WilsonSlicePair a n
  let G := collar_pair_ground (temporal_kernel_ground (a := a) (n := n) hβ)
  let hk := collar_pair_bounds (temporal_kernel_bounds (a := a) (n := n) hβ)
  let Z := ∫ z, h z^2 ∂ν
  let mark := fun i => boundedSignedCollarBin (a := a) (n := n) β B ε i
  let capped := fun x y : Y => if |β * stripContact x.1 x.2 y.1 y.2| ≤ B then (1:ℝ) else 0
  have form (i) : vac ν h (collarReturnProfile ν h (c i)) =
      (∫ p : Y × Y, h p.1^2 * c i p.1 p.2 ∂ν.prod ν) / Z :=
    wilson_collar_mass_integral hβ _ (bounded_signed_collar_bin_bm β B ε i)
  have ib (i) : Integrable (fun p : Y × Y => h p.1^2 * c i p.1 p.2) (ν.prod ν) := by
    have cb : BM (Function.uncurry (c i)) :=
      G.common_outer_collar_bm hk Prod.swap measurable_swap (bounded_signed_collar_bin_bm β B ε i)
    exact ((Replica.bm_comp G.sq_bm measurable_fst).mul cb).int
  have cap_eq : wilsonBoundedCollarMass β B a n =
      (∫ p : Y × Y, h p.1^2 * commonOuterCollar ν D h Prod.swap capped p.1 p.2 ∂ν.prod ν) / Z :=
    wilson_collar_mass_integral hβ _ (wilson_bounded_collar_mark_bm β B)
  simp_rw [form]
  rw [cap_eq, ← Finset.sum_div, ← integral_finsetSum _ (fun i _ => ib i)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  unfold c commonOuterCollar
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  rw [bounded_signed_collar_bin_partition ε0 β B N cover]

/-- Quantitative return-class counting on the pinned stationary path
law from the complete local common weight. Truncation loses only
the exponential action tail, and prior deletions are paid once. -/
theorem wilson_total_collar_pinned_after_removal {β ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 < ε)
    (B : ℝ) (N m : ℕ) (cover : 2*B ≤ (N:ℝ)*ε) :
    let Y := WilsonSlicePair a n
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let h := collarPairGround (top μ (heatR a β))
    let ρ := wilsonVacuumLaw ν h
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let T := fun z : Y × (Fin (2*m+2) → Y) =>
      (z.1, exchangePinnedHistory (pinnedTimeStrip 0 (Fin.last (2*m+1))) z.2)
    let d := fun z : Y × (Fin (2*m+2) → Y) =>
      wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    ∀ r : Y × (Fin (2*m+2) → Y) → ℝ, BM r → (∀ z, 0 ≤ r z) → (∀ z, r z ≤ d z) →
      Real.exp (-ε) * ((max 0 (wilsonTotalCollarMass β a n - 2*Real.exp (-B)))^2 / ((N:ℝ)+1)) ≤
        (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw := by
  intro Y μ ν h ρ path pathLaw T d r rb r0 sub
  let S := Finset.range (N+1)
  let mark := fun i => boundedSignedCollarBin (a := a) (n := n) β B ε i
  have Spos : S.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have partition (x y : Y) : (∑ i ∈ S, mark i x y) ≤ 1 := by
    unfold S mark
    rw [bounded_signed_collar_bin_partition ε0 β B N cover]
    split_ifs <;> norm_num
  have paid := wilson_recurrent_pinned_classes_after_removal hβ ε0.le m S Spos
    (fun i => -B+i*ε) mark
    (fun i _ => bounded_signed_collar_bin_bm β B ε i)
    (fun i _ x y => (bounded_signed_collar_bin_unit β B ε i x y).1)
    (fun i _ x y => (bounded_signed_collar_bin_unit β B ε i x y).2)
    partition (fun _ _ _ _ h => bounded_signed_collar_bin_support h) r rb r0 sub
  dsimp only at paid
  have g := wilson_bounded_collar_mass_partition (a := a) (n := n) hβ ε0 N cover
  dsimp only at g
  have paid' : Real.exp (-ε) * (wilsonBoundedCollarMass β B a n ^ 2 / ((N:ℝ)+1)) ≤
      (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw := by
    simpa only [S, mark, g, Finset.card_range, Nat.cast_add, Nat.cast_one] using paid
  have hm : 0 ≤ wilsonBoundedCollarMass β B a n := by
    have M := wilson_collar_mass_integral (a := a) (n := n) hβ _ (wilson_bounded_collar_mark_bm β B)
    unfold wilsonBoundedCollarMass
    rw [M]
    apply div_nonneg _ (integral_nonneg fun _ => sq_nonneg _)
    apply integral_nonneg
    intro p
    apply mul_nonneg (sq_nonneg _)
    unfold commonOuterCollar
    apply mul_nonneg
    · apply le_min <;> apply (collar_pair_bounds (temporal_kernel_bounds hβ)).rowDensity_nonneg
        (collar_pair_ground (temporal_kernel_ground hβ)).weight
    · dsimp only
      split_ifs <;> norm_num
  have t : max 0 (wilsonTotalCollarMass β a n - 2*Real.exp (-B)) ≤ wilsonBoundedCollarMass β B a n :=
    max_le hm (by linarith only [wilson_common_collar_action_tail (a := a) (n := n) hβ B])
  refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans paid'
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) t 2) (by positivity)

/-- Single-bin compatibility. The finite-cover form also allows
fractional marks, including this one-bin restriction. -/
theorem wilson_recurrent_pinned_bin_after_removal {β b ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (m : ℕ) :
    let Y := WilsonSlicePair a n
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let D := collarPairKernel (fun X Y => Slice.weight a β X Y 1)
    let h := collarPairGround (top μ (heatR a β))
    let ρ := wilsonVacuumLaw ν h
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let c := commonOuterCollar ν D h Prod.swap (signedCollarBin β b ε)
    let T := fun z : Y × (Fin (2*m+2) → Y) =>
      (z.1, exchangePinnedHistory (pinnedTimeStrip 0 (Fin.last (2*m+1))) z.2)
    let d := fun z : Y × (Fin (2*m+2) → Y) =>
      wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2
    ∀ r : Y × (Fin (2*m+2) → Y) → ℝ, BM r → (∀ z, 0 ≤ r z) → (∀ z, r z ≤ d z) →
      Real.exp (-ε) * (vac ν h (collarReturnProfile ν h c))^2 ≤
        (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw := by
  intro Y μ ν D h ρ path pathLaw c T d r rb r0 sub
  have paid := wilson_recurrent_pinned_classes_after_removal hβ ε0 m ({()} : Finset Unit)
    (Finset.singleton_nonempty _) (fun _ => b) (fun _ => signedCollarBin (a := a) (n := n) β b ε)
    (fun _ _ => signed_collar_bin_bm β b ε)
    (fun _ _ x y => (signed_collar_bin_bounds β b ε x y).1)
    (fun _ _ x y => (signed_collar_bin_bounds β b ε x y).2)
    (fun x y => by simpa only [Finset.sum_singleton] using (signed_collar_bin_bounds β b ε x y).2)
    (fun _ _ x y nonzero => by
      by_contra fail
      apply nonzero
      unfold signedCollarBin
      apply Set.indicator_of_notMem
      exact fail) r rb r0 sub
  simpa only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one] using paid


/-- Two independent draws from the common child law supply both collar
orientations. The same comparison holds in any common observation space,
including the physical gauge quotient. -/
theorem Doeblin.Ground.paired_collar_ge_child_overlap {X : Type*}
    [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (G₀ : Ground μ k l h) (hk : Bounds k δ) :
    let ν := μ.prod μ
    let H := collarPairGround h
    let c := commonOuterCollar ν (collarPairKernel k) H Prod.swap (fun _ _ => (1 : ℝ))
    vac ν H (fun p => (rowCommon μ k h p)^2) ≤ vac ν H (collarReturnProfile ν H c) := by
  intro ν H c
  let D := collarPairKernel k
  let G := collar_pair_ground G₀
  have hp := collar_pair_bounds hk
  have cb : BM (Function.uncurry c) :=
    G.common_outer_collar_bm hp Prod.swap measurable_swap (BM.const 1)
  have E (p : (X × X)) : (rowCommon μ k h p)^2 ≤ ∫ y, c p y ∂ν := by
    let A := rowDensity μ k h p.1
    let B := rowDensity μ k h p.2
    let f := fun y => min (A y) (B y)
    have ai := (hk.rowDensity_bm (μ := μ) G₀.bm p.1).int (μ := μ)
    have bi := (hk.rowDensity_bm (μ := μ) G₀.bm p.2).int (μ := μ)
    have f0 (y) : 0 ≤ f y := le_min (hk.rowDensity_nonneg G₀.weight _ _)
      (hk.rowDensity_nonneg G₀.weight _ _)
    have cI : Integrable (c p) ν := (Replica.bm_comp cb (measurable_const.prodMk measurable_id)).int
    have point (q : (X × X)) : f q.1 * f q.2 ≤ c p q := by
      unfold c commonOuterCollar
      rw [mul_one, collar_pair_row G₀, collar_pair_row G₀]
      apply le_min
      · exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (f0 _) (hk.rowDensity_nonneg G₀.weight _ _)
      · exact mul_le_mul (min_le_right _ _) (min_le_left _ _) (f0 _) (hk.rowDensity_nonneg G₀.weight _ _)
    have z := integral_mono (μ := ν) ((ai.inf bi).mul_prod (ai.inf bi)) cI point
    change (∫ q : (X × X), f q.1*f q.2 ∂μ.prod μ) ≤ _ at z
    rw [integral_prod_mul f f] at z
    simpa only [rowCommon, f, A, B, pow_two] using z
  have sqB : BM (fun p => (rowCommon μ k h p)^2) := by
    have b := G₀.row_common_bm hk
    simpa only [pow_two] using b.mul b
  have pB : BM (fun p : (X × X) × (X × X) => H p.1^2 * c p.1 p.2) :=
    (Replica.bm_comp G.sq_bm measurable_fst).mul cb
  rw [G₀.paired_collar_mass_integral hk _ (BM.const 1)]
  rw [integral_prod _ pB.int]
  unfold vac
  apply div_le_div_of_nonneg_right _ G.sq_int_pos.le
  apply integral_mono (μ := ν) (G.sq_bm.mul sqB).int pB.int.integral_prod_left
  intro p
  change H p^2 * (rowCommon μ k h p)^2 ≤ ∫ q, H p^2 * c p q ∂ν
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (E p) (sq_nonneg _)


/-- The temporal representation of the full collar charge. -/
theorem wilson_total_collar_ge_child_overlap {β : ℝ} (hβ : 0 ≤ β) :
    let μ := trans n SUtwo a
    let ν := μ.prod μ
    let k := fun (X Y : Leaf SUtwo a n) => Slice.weight a β X Y 1
    let h := top μ (heatR a β)
    let H := collarPairGround h
    vac ν H (fun p => (rowCommon μ k h p)^2) ≤ wilsonTotalCollarMass β a n := by
  intro μ ν k h H
  exact (temporal_kernel_ground (a := a) (n := n) hβ).paired_collar_ge_child_overlap
    (temporal_kernel_bounds hβ)


/-- The full physical collar is paid by overlap in the actual quotient
child rows, under the native vacuum distribution of parent pairs. -/
theorem gauge_leaf_collar_ge_child_overlap {β : ℝ} (hβ : 0 ≤ β) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let ν := μ.prod μ
    let H := collarPairGround h
    let c := commonOuterCollar ν (collarPairKernel k) H Prod.swap (fun _ _ => (1 : ℝ))
    vac ν H (fun p => (rowCommon μ k h p)^2) ≤ vac ν H (collarReturnProfile ν H c) :=
  (gauge_leaf_ground_normalized hβ).paired_collar_ge_child_overlap
    (gauge_leaf_heat_bounds hβ)


/-- The cutoff-independent action-tail loss can be charged against the
mean square of the actual physical common child weight. -/
theorem gauge_leaf_bounded_collar_pays_child_overlap {β : ℝ} (hβ : 0 ≤ β) (B : ℝ) :
    let X := GaugeLeaf a n
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let ν := μ.prod μ
    let H := collarPairGround h
    let A := pairedRowLogAction (rowDensity μ k h)
    let mark := fun (x y : X × X) => if |A x y| ≤ B then (1:ℝ) else 0
    let c := commonOuterCollar ν (collarPairKernel k) H Prod.swap mark
    vac ν H (fun p => (rowCommon μ k h p)^2) ≤
      vac ν H (collarReturnProfile ν H c) + 2 * Real.exp (-B) :=
  (gauge_leaf_collar_ge_child_overlap hβ).trans
    ((gauge_leaf_ground_normalized hβ).paired_collar_log_action_tail
      (gauge_leaf_heat_bounds hβ) B)


set_option maxHeartbeats 1700000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- A marked class of the physical log action recurs at every even
separation in the native pair history. Earlier removals are charged
only by their total mass, irrespective of the selection of cuts. -/
theorem Doeblin.Ground.log_collar_recurrence_after_removal {X : Type*}
    [MeasurableSpace X] [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {k : X → X → ℝ} {δ l : ℝ} {h : X → ℝ}
    (hk : Bounds k δ) (G : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {b ε : ℝ} (ε0 : 0 ≤ ε) (m : ℕ)
    (mark : (X × X) → (X × X) → ℝ) (mb : BM (Function.uncurry mark))
    (m0 : ∀ p q, 0 ≤ mark p q) (m1 : ∀ p q, mark p q ≤ 1)
    (signed : ∀ p q, mark p q ≠ 0 →
      pairedRowLogAction (rowDensity μ k h) p q ∈ Set.Icc b (b+ε)) :
    let Y := X × X
    let ν := μ.prod μ
    let D := collarPairKernel k
    let H := collarPairGround h
    let ρ := wilsonVacuumLaw ν H
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let c := commonOuterCollar ν D H Prod.swap mark
    let R := rowDensity μ k h
    let T := fun z : Y × (Fin (2*m+2) → Y) =>
      (z.1, pairedPathStripExchange 0 (Fin.last (2*m+1)) z.2)
    let d := fun z : Y × (Fin (2*m+2) → Y) => wilsonHistoryDensity (pairedRow R) z.1 z.2
    ∀ r : Y × (Fin (2*m+2) → Y) → ℝ, BM r → (∀ z, 0 ≤ r z) → (∀ z, r z ≤ d z) →
      Real.exp (-ε) * (vac ν H (collarReturnProfile ν H c))^2 ≤
        (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw := by
  intro Y ν D H ρ path pathLaw c R T d r rb r0 sub
  let J := pairedRow R
  let near := fun p : Y × Y => c p.1 p.2 / J p.1 p.2
  let far := fun p : Y × Y => twistedCollar H Prod.swap c p.1 p.2 / J p.1 p.2
  let B := fun z : Y × (Fin (2*m+2) → Y) =>
    d z * (near (z.1,z.2 0) * far (wilsonHistoryFinalPair z.1 z.2))
  let E := {z | B z ≠ 0}
  let gp := collar_pair_ground G
  let kp := collar_pair_bounds hk
  let : IsProbabilityMeasure ρ := gp.wilson_vacuum_probability
  have ⟨nb,fb,range,recurrence⟩ := G.paired_collar_path_recurrence hk symm mark mb m0 m1 m
  have rowEq : rowDensity ν D H = J := funext fun x => funext (collar_pair_row G x)
  have JB : BM (Function.uncurry J) := rowEq ▸ gp.row_joint_bm kp
  have db : BM d := history_density_joint_bm _ JB _
  have node (i : Fin (2*m+3)) :
      Measurable (fun z : Y × (Fin (2*m+2) → Y) =>
        Fin.cons (α := fun _ => Y) z.1 z.2 i) := by
    induction i using Fin.cases with
    | zero => exact measurable_fst
    | succ i => exact (measurable_pi_apply i).comp measurable_snd
  have bB : BM B := db.mul
    ((Replica.bm_comp nb (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).mul
      (Replica.bm_comp fb ((node (Fin.last (2*m+1)).castSucc).prodMk (node (Fin.last (2*m+2))))))
  have pos (x y) : 0 < R x y := by
    unfold R rowDensity
    exact div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (G.weight.pos _)) (hk.op_pos G.weight x)
  have d0 (z) : 0 ≤ d z := Finset.prod_nonneg fun _ _ => mul_nonneg (pos _ _).le (pos _ _).le
  have rge (z : Y × (Fin (2*m+2) → Y)) : 0 ≤ B z ∧ B z ≤ d z := by
    have nr := range (z.1,z.2 0)
    have fr := range (wilsonHistoryFinalPair z.1 z.2)
    exact ⟨mul_nonneg (d0 z) (mul_nonneg nr.1 fr.2.2.1),
      mul_le_of_le_one_right (d0 z) (mul_le_one₀ nr.2.1 fr.2.2.1 fr.2.2.2)⟩
  have Bmean : (vac ν H (collarReturnProfile ν H c))^2 ≤ ∫ z, B z ∂pathLaw := by
    obtain ⟨C,hC⟩ := bB.2
    have rhs : BM (fun p => ∫ q, B (p,q) ∂path) := by
      refine ⟨bB.1.stronglyMeasurable.integral_prod_right'.measurable, C, fun p => ?_⟩
      have hbound : ∀ᵐ q ∂path, ‖B (p,q)‖ ≤ C := Eventually.of_forall fun q => by
        simpa only [Real.norm_eq_abs] using hC (p,q)
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hbound
    change _ ≤ ∫ z, B z ∂ρ.prod path
    rw [integral_prod _ (bB.int (μ := ρ.prod path)), gp.wilson_vacuum_integral rhs]
    exact recurrence
  have event : MeasurableSet E := bB.1 (measurableSet_singleton 0).compl
  have paid (z : Y × (Fin (2*m+2) → Y)) (hz : z ∈ E) :
      Real.exp (-ε)*d z ≤ d (T z) := by
    let x := z.1
    let q := z.2
    let y := q 0
    let tail := wilsonHistoryFinalPair x q
    have factor : d z * (near (x,y) * far tail) ≠ 0 := hz
    have nonzeroNear : near (x,y) ≠ 0 := fun h => factor (by rw [h,zero_mul,mul_zero])
    have nonzeroFar : far tail ≠ 0 := fun h => factor (by rw [h,mul_zero,mul_zero])
    have a : mark x y ≠ 0 := fun hz => nonzeroNear (by
      change c x y / J x y = 0
      simp [c, commonOuterCollar, hz])
    have b' : mark tail.2.swap tail.1 ≠ 0 := fun hz => nonzeroFar (by
      change twistedCollar H Prod.swap c tail.1 tail.2 / J tail.1 tail.2 = 0
      simp [c, twistedCollar, commonOuterCollar, hz])
    have ha := signed x y a
    have hb := (signed tail.2.swap tail.1 b').1
    rw [G.paired_row_log_action_reciprocal hk symm] at hb
    have e : pairedPathStripAction R x q 0 (Fin.last (2*m+1)) ≤ ε := by
      change pairedRowLogAction R x y + pairedRowLogAction R tail.1 tail.2 ≤ ε
      have amax : pairedRowLogAction R x y ≤ b+ε := ha.2
      change b ≤ -pairedRowLogAction R tail.1 tail.2 at hb
      linarith only [amax,hb]
    have ht : (0 : Fin (2*m+2)) < Fin.last (2*m+1) := by
      change 0 < 2*m+1
      omega
    have law := paired_path_strip_log_density pos x q ht
    change _ ≤ wilsonHistoryDensity J x (pairedPathStripExchange 0 (Fin.last (2*m+1)) q)
    rw [law]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg e)) (d0 z)
  have pres : MeasurePreserving T pathLaw pathLaw :=
    (MeasurePreserving.id ρ).prod (paired_path_strip_preserving μ 0 (Fin.last (2*m+1)))
  have pay := retained_strip_match_after_removal pres event db rb r0 sub
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ε0)) paid
  have be : (∫ z, B z ∂pathLaw) ≤ ∫ z in E, d z ∂pathLaw := by
    rw [← integral_indicator event]
    exact integral_mono (μ := pathLaw) bB.int (db.int.indicator event) (fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz]
        exact (rge z).2
      · rw [Set.indicator_of_notMem hz]
        exact not_ne_iff.mp hz |>.le)
  have minB : BM (fun z => min (r z) (r (T z))) := by
    obtain ⟨C,hC⟩ := rb.2
    refine ⟨rb.1.min (rb.1.comp pres.measurable), C, fun z => ?_⟩
    change |min (r z) (r (T z))| ≤ C
    rw [abs_of_nonneg (le_min (r0 z) (r0 (T z)))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC z))
  exact ((mul_le_mul_of_nonneg_left (Bmean.trans be) (Real.exp_pos _).le).trans pay).trans
    (add_le_add (setIntegral_le_integral (s := E) (μ := pathLaw) minB.int
      (Eventually.of_forall fun z => le_min (r0 z) (r0 (T z)))) le_rfl)


/-- The recurrent two-collar ownership estimate on the actual
gauge-quotient path law. The action bin is evaluated on the physical
transition rows, rather than on the temporal representatives. -/
theorem gauge_leaf_recurrent_collar_after_removal {β b ε : ℝ} (hβ : 0 ≤ β) (ε0 : 0 ≤ ε)
    (m : ℕ)
    (mark : (GaugeLeaf a n × GaugeLeaf a n) → (GaugeLeaf a n × GaugeLeaf a n) → ℝ)
    (mb : BM (Function.uncurry mark))
    (m0 : ∀ p q, 0 ≤ mark p q) (m1 : ∀ p q, mark p q ≤ 1) :
    let X := GaugeLeaf a n
    let μ := gaugeLeafHaar a n
    let ν := μ.prod μ
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let H := collarPairGround h
    let ρ := wilsonVacuumLaw ν H
    let path := Measure.pi (fun _ : Fin (2*m+2) => ν)
    let pathLaw := ρ.prod path
    let c := commonOuterCollar ν (collarPairKernel k) H Prod.swap mark
    let R := rowDensity μ k h
    let T := fun z : (X × X) × (Fin (2*m+2) → X × X) =>
      (z.1, pairedPathStripExchange 0 (Fin.last (2*m+1)) z.2)
    let d := fun z : (X × X) × (Fin (2*m+2) → X × X) =>
      wilsonHistoryDensity (gaugeLeafPairRow hβ) z.1 z.2
    (∀ p q, mark p q ≠ 0 → pairedRowLogAction R p q ∈ Set.Icc b (b+ε)) →
    ∀ r : (X × X) × (Fin (2*m+2) → X × X) → ℝ,
      BM r → (∀ z, 0 ≤ r z) → (∀ z, r z ≤ d z) →
      Real.exp (-ε) * (vac ν H (collarReturnProfile ν H c))^2 ≤
        (∫ z, min (r z) (r (T z)) ∂pathLaw) + 2 * ∫ z, (d z-r z) ∂pathLaw :=
  (gauge_leaf_ground_normalized hβ).log_collar_recurrence_after_removal
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) ε0 m mark mb m0 m1


/-- The accepted part of a selected history can be estimated from its
mean positive action. Equivalently, a signed action estimate suffices
if the selected reverse law is charged with its exact mass. -/
theorem common_mass_from_selected_signed_action {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {p q A : Y → ℝ}
    (pb : BM p) (qb : BM q) (ab : BM A)
    (p0 : ∀ y, 0 ≤ p y) (q0 : ∀ y, 0 ≤ q y)
    (ratio : ∀ y, q y = Real.exp (-A y) * p y)
    (mass : 0 < ∫ y, p y ∂μ) :
    let m := ∫ y, p y ∂μ
    m * Real.exp (-((∫ y, p y * A y ∂μ) + Real.exp (-1) * (∫ y, q y ∂μ)) / m) ≤
      ∫ y, min (p y) (q y) ∂μ := by
  intro m
  let v := fun y => max (A y) 0
  let d := fun y => p y / m
  have db : BM d := by
    simpa only [d, div_eq_mul_inv] using pb.mul (BM.const m⁻¹)
  have vb : BM v := by
    obtain ⟨C, hC⟩ := ab.2
    refine ⟨ab.1.max measurable_const,C,fun y => ?_⟩
    change |max (A y) 0| ≤ C
    by_cases h : 0 ≤ A y
    · rw [max_eq_left h]
      exact hC y
    · rw [max_eq_right (le_of_not_ge h),abs_zero]
      exact (abs_nonneg _).trans (hC y)
  have d0 (y) : 0 ≤ d y := div_nonneg (p0 y) mass.le
  have minB : BM (fun y => min (p y) (q y)) := by
    obtain ⟨C,hC⟩ := pb.2
    refine ⟨pb.1.min qb.1,C,fun y => ?_⟩
    rw [abs_of_nonneg (le_min (p0 y) (q0 y))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC y))
  have point (y) : p y * Real.exp (-v y) = min (p y) (q y) := by
    rcases le_total 0 (A y) with h | h
    · have e := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)) (p0 y)
      rw [show v y = A y from max_eq_left h, min_eq_right (by rw [ratio]; simpa using e)]
      rw [ratio, mul_comm]
    · have e := mul_le_mul_of_nonneg_right
        (Real.one_le_exp_iff.mpr (neg_nonneg.mpr h)) (p0 y)
      rw [show v y = 0 from max_eq_right h, neg_zero, Real.exp_zero, mul_one,
        min_eq_left (by rw [ratio]; simpa using e)]
  have norm : (∫ y, d y ∂μ) = 1 := by
    rw [show (∫ y, d y ∂μ) = m / m from integral_div _ _]
    exact div_self mass.ne'
  have expInt : Integrable (fun y => d y * Real.exp (-v y)) μ := by
    simp_rw [d,div_mul_eq_mul_div,point]
    exact minB.int.div_const _
  have est := nonneg_density_exp_mean d0 db.int (db.mul vb).int expInt norm
  have pv (y) : p y * v y ≤ p y * A y + Real.exp (-1) * q y := by
    rcases le_total 0 (A y) with h | h
    · rw [show v y = A y from max_eq_left h]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (q0 y))
    · have e : -A y ≤ Real.exp (-1) * Real.exp (-A y) := by
        rw [← Real.exp_add]
        simpa only [← sub_eq_add_neg, sub_add_cancel, show (-1 - A y + 1) = -A y by ring]
          using Real.add_one_le_exp (-1 - A y)
      rw [show v y = 0 from max_eq_right h, mul_zero, ratio, ← mul_assoc]
      nlinarith only [mul_le_mul_of_nonneg_right e (p0 y)]
  have paid := integral_mono (μ := μ) (pb.mul vb).int
    ((pb.mul ab).int.add (qb.int.const_mul (Real.exp (-1)))) pv
  change _ ≤ ∫ y, p y * A y + Real.exp (-1) * q y ∂μ at paid
  rw [integral_add (f := fun y => p y * A y) (g := fun y => Real.exp (-1) * q y)
    (pb.mul ab).int (qb.int.const_mul _), integral_const_mul] at paid
  have E (y) : d y * v y = p y * v y / m := div_mul_eq_mul_div _ _ _
  have R (y) : d y * Real.exp (-v y) = min (p y) (q y) / m := by
    rw [show d y = p y / m from rfl, div_mul_eq_mul_div, point]
  simp_rw [E,R,integral_div] at est
  have upper := div_le_div_of_nonneg_right paid mass.le
  rw [mul_comm m]
  apply (le_div_iff₀ mass).1
  apply le_trans _ est
  apply Real.exp_le_exp.mpr
  simpa only [neg_div] using neg_le_neg upper


/-- A weighted selection of original histories can be charged against
the actual remaining exchange after arbitrary earlier deletions. -/
theorem selected_strip_exchange_from_signed_action {Y : Type*}
    [MeasurableSpace Y] [Nonempty Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    {T : Y → Y} (pres : MeasurePreserving T μ μ) {d r w A : Y → ℝ}
    (db : BM d) (rb : BM r) (wb : BM w) (ab : BM A)
    (r0 : ∀ y, 0 ≤ r y) (sub : ∀ y, r y ≤ d y) (w0 : ∀ y, 0 ≤ w y)
    (likelihood : ∀ y, d (T y) = Real.exp (-A y) * d y)
    (mass : 0 < ∫ y, w y * d y ∂μ) :
    let m := ∫ y, w y * d y ∂μ
    m * Real.exp (-((∫ y, (w y * d y) * A y ∂μ) +
      Real.exp (-1) * (∫ y, w y * d (T y) ∂μ)) / m) ≤
      (∫ y, w y * min (r y) (r (T y)) ∂μ) +
        (∫ y, w y * (d y - r y) ∂μ) + ∫ y, w y * (d (T y) - r (T y)) ∂μ := by
  intro m
  let L := fun y => d y - r y
  have l0 (y) : 0 ≤ L y := sub_nonneg.mpr (sub y)
  have d0 (y) : 0 ≤ d y := (r0 y).trans (sub y)
  have dtb := Replica.bm_comp db pres.measurable
  have rtb := Replica.bm_comp rb pres.measurable
  have lb : BM L := db.sub rb
  have ltb := Replica.bm_comp lb pres.measurable
  have wl := wb.mul lb
  have wlt := wb.mul ltb
  have bound := common_mass_from_selected_signed_action (μ := μ)
    (wb.mul db) (wb.mul dtb) ab (fun y => mul_nonneg (w0 y) (d0 y))
    (fun y => mul_nonneg (w0 y) (d0 (T y))) (fun y => by rw [likelihood]; ring) mass
  apply bound.trans
  have minBM {a b : Y → ℝ} (aB : BM a) (bB : BM b)
      (a0 : ∀ y, 0 ≤ a y) (b0 : ∀ y, 0 ≤ b y) : BM (fun y => min (a y) (b y)) := by
    obtain ⟨C,hC⟩ := aB.2
    refine ⟨aB.1.min bB.1,C,fun y => ?_⟩
    rw [abs_of_nonneg (le_min (a0 y) (b0 y))]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hC y))
  have f := minBM (wb.mul db) (wb.mul dtb)
    (fun y => mul_nonneg (w0 y) (d0 y)) (fun y => mul_nonneg (w0 y) (d0 (T y)))
  have g := wb.mul (minBM rb rtb r0 (fun y => r0 (T y)))
  have point (y) : min (w y * d y) (w y * d (T y)) ≤
      w y * min (r y) (r (T y)) + w y * L y + w y * L (T y) := by
    have inside : min (d y) (d (T y)) ≤ min (r y) (r (T y)) + L y + L (T y) := by
      rcases le_total (r y) (r (T y)) with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by dsimp only [L]; linarith only [l0 (T y)])
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by dsimp only [L]; linarith only [l0 y])
    rw [← mul_min_of_nonneg _ _ (w0 y), ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left inside (w0 y)
  have hi := integral_mono (μ := μ) f.int ((g.int.add wl.int).add wlt.int) point
  change _ ≤ ∫ y, w y * min (r y) (r (T y)) + w y * L y + w y * L (T y) ∂μ at hi
  rw [integral_add (f := fun y => w y * min (r y) (r (T y)) + w y * L y)
    (g := fun y => w y * L (T y)) (g.int.add wl.int) wlt.int,
    integral_add (f := fun y => w y * min (r y) (r (T y))) (g := fun y => w y * L y)
      g.int wl.int] at hi
  exact hi

/-- The gauge-invariant seam action is a bounded measurable test at
each finite regulator. The bound is used for integrability. -/
theorem gauge_leaf_pinned_strip_action_bm {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : GaugeLeaf a n × GaugeLeaf a n) (s t : Fin N) :
    let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
    BM (fun q => pairedPathStripAction R p q s t) := by
  intro R
  let A := fun q => pairedPathStripAction R p q s t
  let X := GaugeLeaf a n
  have rc : Continuous (Function.uncurry R) := gauge_leaf_row_cont hβ
  have rp (x y : X) : 0 < R x y := by
    have hk := gauge_leaf_heat_bounds (a := a) (n := n) hβ
    have G := gauge_leaf_ground_normalized (a := a) (n := n) hβ
    unfold R rowDensity
    exact div_pos (mul_pos (hk.pos.trans_le (hk.low x y)) (G.weight.pos y))
      (hk.op_pos G.weight x)
  have node (i : Fin (N+1)) :
      Continuous (fun q : Fin N → X × X => Fin.cons (α := fun _ => X × X) p q i) := by
    induction i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_apply j
  have seam (i : Fin N) : Continuous (fun q : Fin N → X × X =>
      pairedRowLogAction R (Fin.cons (α := fun _ => X × X) p q i.castSucc)
        (Fin.cons (α := fun _ => X × X) p q i.succ)) := by
    let u := fun q : Fin N → X × X => Fin.cons (α := fun _ => X × X) p q i.castSucc
    let v := fun q : Fin N → X × X => Fin.cons (α := fun _ => X × X) p q i.succ
    have uc : Continuous u := node i.castSucc
    have vc : Continuous v := node i.succ
    have d₀ := (rc.comp (uc.fst.prodMk vc.fst)).mul (rc.comp (uc.snd.prodMk vc.snd))
    have c₀ := (rc.comp (uc.snd.prodMk vc.fst)).mul (rc.comp (uc.fst.prodMk vc.snd))
    exact (d₀.log (fun q => (mul_pos (rp _ _) (rp _ _)).ne')).sub
      (c₀.log (fun q => (mul_pos (rp _ _) (rp _ _)).ne'))
  have ac : Continuous A := (seam s).add (seam t)
  obtain ⟨C,hC⟩ := (isCompact_univ.image ac.abs).bddAbove
  exact ⟨ac.measurable,C,fun q => hC ⟨q,Set.mem_univ _,rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- A selected physical collar is paid by its mean signed seam action.
All the weights use the actual pinned histories on the gauge quotient. -/
theorem gauge_leaf_selected_strip_exchange {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : GaugeLeaf a n × GaugeLeaf a n) {s t : Fin N} (hst : s < t)
    {r w : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ} (rb : BM r) (wb : BM w)
    (r0 : ∀ q, 0 ≤ r q) (w0 : ∀ q, 0 ≤ w q)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) p q) :
    let μ := gaugeLeafHaar a n
    let R := rowDensity μ (gaugeLeafHeat β) (gaugeLeafGround hβ)
    let ν := Measure.pi (fun _ : Fin N => μ.prod μ)
    let T := pairedPathStripExchange s t
    let d := wilsonHistoryDensity (gaugeLeafPairRow hβ) p
    let A := fun q => pairedPathStripAction R p q s t
    let m := ∫ q, w q * d q ∂ν
    0 < m →
    m * Real.exp (-((∫ q, (w q * d q) * A q ∂ν) +
      Real.exp (-1) * (∫ q, w q * d (T q) ∂ν)) / m) ≤
      (∫ q, w q * min (r q) (r (T q)) ∂ν) +
        (∫ q, w q * (d q - r q) ∂ν) + ∫ q, w q * (d (T q) - r (T q)) ∂ν := by
  intro μ R ν T d A m hm
  have db : BM d := by
    have b := history_density_bm (gaugeLeafPairRow hβ) p (gauge_leaf_pair_row_bm hβ)
      (fun _ => (1 : ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have ab : BM A := gauge_leaf_pinned_strip_action_bm hβ p s t
  exact selected_strip_exchange_from_signed_action (paired_path_strip_preserving μ s t)
    db rb wb ab r0 sub w0 (fun q => gauge_leaf_pinned_strip_log_density hβ p q hst) hm


/-- Forgetting frame information can only lower the selected mean log
action. Both orientations must project to the corresponding physical
laws. The selection is made on the projected records. -/
theorem projected_selected_log_action_le {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Y] [Nonempty Z] {μ : Measure Y} {ν : Measure Z}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : Y → Z) (pm : Measurable π)
    {p q A : Y → ℝ} {P Q B w : Z → ℝ}
    (pb : BM p) (qb : BM q) (ab : BM A) (Pb : BM P)
    (bb : BM B) (wb : BM w)
    (p0 : ∀ y, 0 ≤ p y) (w0 : ∀ z, 0 ≤ w z)
    (ratio : ∀ y, q y = Real.exp (-A y) * p y)
    (ratio' : ∀ z, Q z = Real.exp (-B z) * P z)
    (left : ∀ f, BM f → (∫ y, p y * f (π y) ∂μ) = ∫ z, P z * f z ∂ν)
    (right : ∀ f, BM f → (∫ y, q y * f (π y) ∂μ) = ∫ z, Q z * f z ∂ν) :
    (∫ z, P z * (w z * B z) ∂ν) ≤ ∫ y, p y * (w (π y) * A y) ∂μ := by
  have expB : BM (fun z => Real.exp (B z)) := by
    obtain ⟨C,hC⟩ := bb.2
    refine ⟨Real.measurable_exp.comp bb.1,Real.exp C,fun z => ?_⟩
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC z))
  let F := fun z => w z * B z + w z
  let H := fun z => w z * Real.exp (B z)
  have fb : BM F := by
    simpa only [F,neg_one_mul,sub_neg_eq_add] using (wb.mul bb).sub ((BM.const (-1:ℝ)).mul wb)
  have hb : BM H := wb.mul expB
  have fI := (pb.mul (Replica.bm_comp fb pm)).int (μ := μ)
  have hI := (qb.mul (Replica.bm_comp hb pm)).int (μ := μ)
  have aI := (pb.mul ((Replica.bm_comp wb pm).mul ab)).int (μ := μ)
  have point (y) : p y * F (π y) - q y * H (π y) ≤ p y * (w (π y) * A y) := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (B (π y) - A y))
      (mul_nonneg (p0 y) (w0 (π y)))
    have eq : p y * F (π y) - q y * H (π y) =
        (p y * w (π y)) * (B (π y) + 1 - Real.exp (B (π y) - A y)) := by
      rw [ratio,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]
      unfold F H
      ring
    rw [eq]
    nlinarith only [e]
  have I := integral_mono (μ := μ) (fI.sub hI) aI point
  change (∫ y, p y * F (π y) - q y * H (π y) ∂μ) ≤ _ at I
  rw [integral_sub fI hI, left F fb, right H hb] at I
  have aux (z) : Q z * H z = P z * w z := by
    unfold H
    rw [ratio']
    calc
      Real.exp (-B z) * P z * (w z * Real.exp (B z)) =
          (Real.exp (-B z) * Real.exp (B z)) * (P z * w z) := by ring
      _ = _ := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  simp_rw [aux] at I
  have e (z) : P z * F z = P z * (w z * B z) + P z * w z := by unfold F; ring
  simp_rw [e] at I
  rwa [integral_add ((Pb.mul (wb.mul bb)).int (μ := ν)) ((Pb.mul wb).int (μ := ν)),
    add_sub_cancel_right] at I


set_option maxHeartbeats 1200000 in
/-- The actual physical two-seam action, averaged over any selection
of physical histories, is bounded by the same mean of the two
temporal contact terms in any common transported frame. -/
theorem gauge_leaf_selected_action_le_transported {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (u : Thread SUtwo a n) (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    (w : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ) (wb : BM w) (w0 : ∀ q, 0 ≤ w q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
    let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) s t
    let B := fun q => pairedPathStripAction R pp q s t
    (∫ q, g q * (w q * B q) ∂ν) ≤ ∫ q, d q * (w (π q) * A q) ∂μ := by
  intro μ ν π pp d g R A B
  let T := exchangeTransportedPinnedStrip u s t
  let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pmb : Measurable π := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have tpres : MeasurePreserving T μ μ := exchange_transported_pinned_strip_preserving u s t
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have gb : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) pp
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have d0 (q) : 0 ≤ d q := direct_path_nonneg hβ p q
  have cont : Continuous (pinnedStripRepaint (N := N) u⁻¹) := by
    apply continuous_pi
    intro j
    apply (continuous_fst.comp (continuous_apply j)).prodMk
    apply continuous_pi
    intro e
    change Continuous (fun q : Fin N → WilsonSlicePair a n =>
      (u⁻¹) e.1 * (q j).2 e * ((u⁻¹) (forward a e.1 e.2))⁻¹)
    have kj : Continuous (fun q : Fin N → WilsonSlicePair a n => q j) := continuous_apply j
    exact (continuous_const.mul ((continuous_apply e).comp kj.snd)).mul continuous_const
  have ac : Continuous A :=
    (pinned_time_strip_action_continuous β (pinnedStripRepaintPair u⁻¹ p) s t).comp cont
  have ab : BM A := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image ac.abs).bddAbove
    exact ⟨ac.measurable,C,fun q => hC ⟨q,Set.mem_univ _,rfl⟩⟩
  have bb : BM B := gauge_leaf_pinned_strip_action_bm hβ pp s t
  exact projected_selected_log_action_le π pmb db (Replica.bm_comp db tpres.measurable) ab
    gb bb wb d0 w0
    (fun q => exchange_transported_pinned_strip_density hβ u p q hst)
    (fun q => gauge_leaf_pinned_strip_log_density hβ pp q hst)
    (fun f fb => gauge_leaf_pinned_history_integral hβ N p f fb)
    (fun f fb => gauge_leaf_transported_strip_integral hβ u s t p f fb)


/-- Signed contact costs in one common frame directly fund a physical
exchange, even when the surviving histories were selected using every
physical slice and have already lost mass at other cuts. -/
theorem gauge_leaf_selected_exchange_from_transported_cost {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (u : Thread SUtwo a n) (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {r w : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ} (rb : BM r) (wb : BM w)
    (r0 : ∀ q, 0 ≤ r q) (w0 : ∀ q, 0 ≤ w q)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p)
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) s t
    let m := ∫ q, w q * g q ∂ν
    0 < m →
    m * Real.exp (-((∫ q, d q * (w (π q) * A q) ∂μ) +
      Real.exp (-1) * (∫ q, w q * g (S q) ∂ν)) / m) ≤
      (∫ q, w q * min (r q) (r (S q)) ∂ν) +
        (∫ q, w q * (g q - r q) ∂ν) + ∫ q, w q * (g (S q) - r (S q)) ∂ν := by
  intro μ ν π d g S A m hm
  let pp := Prod.map gaugeLeaf gaugeLeaf p
  let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
  let B := fun q => pairedPathStripAction R pp q s t
  have comp := gauge_leaf_selected_action_le_transported hβ u p hst w wb w0
  change (∫ q, g q * (w q * B q) ∂ν) ≤ ∫ q, d q * (w (π q) * A q) ∂μ at comp
  have eq (q) : (w q * g q) * B q = g q * (w q * B q) := by ring
  have bound := gauge_leaf_selected_strip_exchange hβ pp hst rb wb r0 w0 sub hm
  change m * Real.exp (-((∫ q, (w q * g q) * B q ∂ν) +
      Real.exp (-1) * (∫ q, w q * g (S q) ∂ν)) / m) ≤ _ at bound
  simp_rw [eq] at bound
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm.le) bound
  exact div_le_div_of_nonneg_right (neg_le_neg (add_le_add comp le_rfl)) hm.le


/-- The physical exterior retains both pins and every slice outside
the exchanged interior. It is the fixed record used to select a
common collar. -/
def physicalStripExterior {X : Type*} {N : ℕ} (p : X × X) (s t : Fin N)
    (q : Fin N → X × X) : {i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → X × X :=
  fun i => Fin.cons (α := fun _ => X × X) p q i.1

theorem physical_strip_exterior_fixed {X : Type*} {N : ℕ} (p : X × X) (s t : Fin N)
    (q : Fin N → X × X) :
    physicalStripExterior p s t (pairedPathStripExchange s t q) = physicalStripExterior p s t q := by
  funext i
  simpa only [physicalStripExterior,if_neg i.2] using paired_path_strip_node p q s t i.1

theorem physical_strip_exterior_measurable {X : Type*} [MeasurableSpace X] {N : ℕ}
    (p : X × X) (s t : Fin N) :
    Measurable (physicalStripExterior p s t) := by
  apply measurable_pi_lambda
  intro i
  let node (j : Fin (N+1)) (q : Fin N → X × X) := Fin.cons (α := fun _ => X × X) p q j
  have jM (j : Fin (N+1)) : Measurable (node j) := by
    induction j using Fin.cases with
    | zero => exact measurable_const
    | succ k => exact measurable_pi_apply k
  exact jM i.1

/-- A physical strip exchange retains the original marked exterior.
Consequently different exterior classes cannot contribute to its
common child, and the correctly marked contributions sum exactly. -/
theorem gauge_leaf_strip_common_by_exterior {N : ℕ} {I : Type*} [Fintype I]
    (p : GaugeLeaf a n × GaugeLeaf a n) (s t : Fin N)
    (cell : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
      GaugeLeaf a n × GaugeLeaf a n) → I)
    (meas : ∀ i, MeasurableSet (cell ⁻¹' {i}))
    {left right : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    (lb : BM left) (rb : BM right) (l0 : ∀ q, 0 ≤ left q) (r0 : ∀ q, 0 ≤ right q) :
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let E := physicalStripExterior p s t
    let cut := fun i => (cell ∘ E) ⁻¹' {i}
    (∀ i j, i ≠ j → ∀ q, min ((cut i).indicator left q) ((cut j).indicator right (S q)) = 0) ∧
    (∫ q, min (left q) (right (S q)) ∂ν) =
      ∑ i, ∫ q, min ((cut i).indicator left q) ((cut i).indicator right (S q)) ∂ν := by
  classical
  intro ν S E cut
  have mem (i : I) (q) : q ∈ cut i ↔ cell (E q) = i := Iff.rfl
  have fixed (q) : E (S q) = E q := physical_strip_exterior_fixed p s t q
  have sm := (paired_path_strip_preserving (gaugeLeafHaar a n) s t).measurable
  have measurableCut (i : I) : MeasurableSet (cut i) :=
    (physical_strip_exterior_measurable p s t) (meas i)
  let F (i : I) q := min ((cut i).indicator left q) ((cut i).indicator right (S q))
  have restrict (i : I) (q) : F i q =
      (cut i).indicator (fun q => min (left q) (right (S q))) q := by
    by_cases h : q ∈ cut i
    · have h' : S q ∈ cut i := (mem _ _).2 (by rw [fixed]; exact (mem _ _).1 h)
      simp only [F, Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : S q ∉ cut i := fun hq => h ((mem _ _).2 (by simpa only [fixed] using (mem _ _).1 hq))
      simp only [F, Set.indicator_of_notMem h, Set.indicator_of_notMem h', min_self]
  refine ⟨?_,?_⟩
  · intro i j ne q
    by_cases h : q ∈ cut i
    · have h' : S q ∉ cut j := by
        intro hq
        apply ne
        exact ((mem _ _).1 h).symm.trans (by simpa only [fixed] using (mem _ _).1 hq)
      rw [Set.indicator_of_mem h, Set.indicator_of_notMem h', min_eq_right (l0 q)]
    · rw [Set.indicator_of_notMem h, min_eq_left]
      exact Set.indicator_nonneg (fun y _ => r0 y) _
  · have int (i : I) : Integrable (F i) ν := by
      rw [show F i = _ from funext (restrict i)]
      exact (lb.int.inf (Replica.bm_comp rb sm).int).indicator (measurableCut i)
    rw [← integral_finsetSum Finset.univ (fun i _ => int i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun q => ?_
    change min (left q) (right (S q)) = ∑ i, F i q
    rw [Finset.sum_eq_single (cell (E q))]
    · rw [restrict, Set.indicator_of_mem ((mem _ _).2 rfl)]
    · intro i _ hi
      rw [restrict, Set.indicator_of_notMem (fun h => hi ((mem _ _).1 h).symm)]
    · simp

/-- A collar selected by its fixed physical exterior has equal mass
in both orientations. Only removals from that same collar are charged. -/
theorem gauge_leaf_exterior_exchange_from_physical_mean {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
      GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    (rb : BM r) (WB : BM W) (r0 : ∀ q, 0 ≤ r q) (W0 : ∀ x, 0 ≤ W x)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q) :
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let w := W ∘ physicalStripExterior pp s t
    let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
    let B := fun q => pairedPathStripAction R pp q s t
    let m := ∫ q, w q * g q ∂ν
    ∀ C : ℝ, 0 < m → (∫ q, g q * (w q * B q) ∂ν) ≤ m * C →
      m * Real.exp (-(C + Real.exp (-1))) ≤
        (∫ q, w q * min (r q) (r (S q)) ∂ν) + 2 * ∫ q, w q * (g q - r q) ∂ν := by
  intro ν pp g S w R B m C hm cost
  have wb : BM w := Replica.bm_comp WB (physical_strip_exterior_measurable pp s t)
  have meas : MeasurePreserving S ν ν := paired_path_strip_preserving (gaugeLeafHaar a n) s t
  have fixed (q) : w (S q) = w q :=
    congrArg W (physical_strip_exterior_fixed pp s t q)
  have gB : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) pp
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have flipIntegral (v : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ) (vb : BM v) :
      (∫ q, w q * v (S q) ∂ν) = ∫ q, w q * v q ∂ν := by
    let F := fun q => w q * v q
    have e (q) : w q * v (S q) = F (S q) := by
      change _ = w (S q) * v (S q)
      rw [fixed]
    simp_rw [e]
    have ints : AEStronglyMeasurable F (ν.map S) := by
      rw [meas.map_eq]
      exact (wb.mul vb).1.aestronglyMeasurable
    rw [← integral_map meas.measurable.aemeasurable ints,meas.map_eq]
  have equal : (∫ q, w q * g (S q) ∂ν) = m := flipIntegral g gB
  have eqLoss : (∫ q, w q * (g (S q) - r (S q)) ∂ν) = ∫ q, w q * (g q - r q) ∂ν :=
    flipIntegral (fun q => g q - r q) (gB.sub rb)
  have bound := gauge_leaf_selected_strip_exchange hβ pp hst
    rb wb (r0 := r0) (fun q => W0 (physicalStripExterior pp s t q))
    sub hm
  change m * Real.exp (-((∫ q, (w q * g q) * B q ∂ν) +
    Real.exp (-1) * (∫ q, w q * g (S q) ∂ν)) / m) ≤
      (∫ q, w q * min (r q) (r (S q)) ∂ν) +
        (∫ q, w q * (g q - r q) ∂ν) + ∫ q, w q * (g (S q) - r (S q)) ∂ν at bound
  have e (q) : (w q * g q) * B q = g q * (w q * B q) := by ring
  simp_rw [e] at bound
  rw [equal,eqLoss] at bound
  rw [add_assoc, ← two_mul] at bound

  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hm.le) bound
  rw [neg_div]
  exact neg_le_neg ((div_le_iff₀ hm).2 (by linarith only [cost]))


/-- When the selection reads the retained physical exterior, both
orientations assign it exactly the same mass. Coverage can therefore
be paid by one selected mean over the true Wilson path law. -/
theorem gauge_leaf_exterior_exchange_from_transported_cost {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (u : Thread SUtwo a n) (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
      GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    (rb : BM r) (WB : BM W) (r0 : ∀ q, 0 ≤ r q) (W0 : ∀ x, 0 ≤ W x)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let w := W ∘ physicalStripExterior pp s t
    let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair u⁻¹ p)
      (pinnedStripRepaint u⁻¹ q) s t
    let m := ∫ q, w q * g q ∂ν
    ∀ C : ℝ, 0 < m → (∫ q, d q * (w (π q) * A q) ∂μ) ≤ m * C →
      m * Real.exp (-(C + Real.exp (-1))) ≤
        (∫ q, w q * min (r q) (r (S q)) ∂ν) + 2 * ∫ q, w q * (g q - r q) ∂ν := by
  intro μ ν π pp d g S w A m C hm cost
  have wb : BM w := Replica.bm_comp WB (physical_strip_exterior_measurable pp s t)
  have mono := gauge_leaf_selected_action_le_transported hβ u p hst w wb
    (fun q => W0 (physicalStripExterior pp s t q))
  exact gauge_leaf_exterior_exchange_from_physical_mean hβ p hst rb WB r0 W0 sub C hm
    (mono.trans cost)


set_option maxHeartbeats 1400000 in
/-- Each exterior chart may supply its own aligning frame. Signed
costs add before taking the exponential, with no factor depending
on how many charts were used. -/
theorem gauge_leaf_exterior_exchange_from_chart_costs {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} {ι : Type*} (charts : Finset ι) (frame : ι → Thread SUtwo a n)
    (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    (W : ι → ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
      GaugeLeaf a n × GaugeLeaf a n) → ℝ)
    (rb : BM r) (WB : ∀ i ∈ charts, BM (W i))
    (r0 : ∀ q, 0 ≤ r q) (W0 : ∀ i ∈ charts, ∀ x, 0 ≤ W i x)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let w := fun i => W i ∘ physicalStripExterior pp s t
    let total := fun q => ∑ i ∈ charts, w i q
    let A := fun i q => pinnedTimeStripAction β (pinnedStripRepaintPair (frame i)⁻¹ p)
      (pinnedStripRepaint (frame i)⁻¹ q) s t
    let m := ∫ q, total q * g q ∂ν
    ∀ C : ℝ, 0 < m →
      (∑ i ∈ charts, ∫ q, d q * (w i (π q) * A i q) ∂μ) ≤ m * C →
      m * Real.exp (-(C + Real.exp (-1))) ≤
        (∫ q, total q * min (r q) (r (S q)) ∂ν) + 2 * ∫ q, total q * (g q - r q) ∂ν := by
  classical
  intro μ ν π pp d g S w total A m C hm cost
  let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
  let B := fun q => pairedPathStripAction R pp q s t
  let Wsum := fun x => ∑ i ∈ charts, W i x
  have ws : BM Wsum := by
    have sum_bm (U : Finset ι) (hU : ∀ i ∈ U, BM (W i)) :
        BM (fun x => ∑ i ∈ U, W i x) := by
      induction U using Finset.induction_on with
      | empty => simpa using (BM.const (0 : ℝ))
      | insert i V hi ih =>
        have b := hU i (Finset.mem_insert_self i V)
        have c := ih (fun j hj => hU j (Finset.mem_insert_of_mem hj))
        have acc := b.sub ((BM.const (-1:ℝ)).mul c)
        simpa only [Finset.sum_insert hi,neg_one_mul,sub_neg_eq_add] using acc
    exact sum_bm charts WB
  have ws0 (x) : 0 ≤ Wsum x := Finset.sum_nonneg fun i hi => W0 i hi x
  have wb (i) (hi : i ∈ charts) : BM (w i) :=
    Replica.bm_comp (WB i hi) (physical_strip_exterior_measurable pp s t)
  have gB : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) pp
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have bb : BM B := gauge_leaf_pinned_strip_action_bm hβ pp s t
  have compare (i) (hi : i ∈ charts) :
      (∫ q, g q * (w i q * B q) ∂ν) ≤ ∫ q, d q * (w i (π q) * A i q) ∂μ :=
    gauge_leaf_selected_action_le_transported hβ (frame i) p hst (w i) (wb i hi)
      (fun q => W0 i hi (physicalStripExterior pp s t q))
  have eq (q) : g q * (total q * B q) = ∑ i ∈ charts, g q * (w i q * B q) := by
    unfold total
    rw [Finset.sum_mul, Finset.mul_sum]
  have budget : (∫ q, g q * (total q * B q) ∂ν) ≤ m * C := by
    simp_rw [eq]
    rw [integral_finsetSum charts (fun i hi => (gB.mul ((wb i hi).mul bb)).int (μ := ν))]
    exact (Finset.sum_le_sum compare).trans cost
  exact gauge_leaf_exterior_exchange_from_physical_mean hβ p hst rb ws r0 ws0 sub C hm budget

set_option maxHeartbeats 2200000 in
/-- Conditional choice of the aligning frame is legal on the fixed
exterior of the actual histories. The resulting signed temporal
cost controls the physical one after forgetting the frames. -/
theorem gauge_leaf_selected_action_le_exterior_aligned {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U)
    (w : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ) (wb : BM w) (w0 : ∀ q, 0 ≤ w q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let R := rowDensity (gaugeLeafHaar a n) (gaugeLeafHeat β) (gaugeLeafGround hβ)
    let u := fun q => U (pinnedTimeStripExterior p s t q)
    let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair (u q)⁻¹ p)
      (pinnedStripRepaint (u q)⁻¹ q) s t
    let B := fun q => pairedPathStripAction R pp q s t
    (∫ q, g q * (w q * B q) ∂ν) ≤ ∫ q, d q * (w (π q) * A q) ∂μ := by
  intro μ ν π pp d g R u A B
  let T := fun q => exchangeTransportedPinnedStrip (u q) s t q
  have pm := (gauge_leaf_haar_preserving (a := a) (n := n)).measurable
  have pmb : Measurable π := measurable_pi_lambda _ fun j =>
    ((pm.comp measurable_fst).prodMk (pm.comp measurable_snd)).comp (measurable_pi_apply j)
  have tpres : MeasurePreserving T μ μ := exterior_selected_strip_preserving p s t U Um
  have db : BM d := by
    have b := history_density_bm (wilsonDirectPairRow β) p (direct_pair_row_bm hβ)
      (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have gb : BM g := by
    have b := history_density_bm (gaugeLeafPairRow hβ) pp
      (gauge_leaf_pair_row_bm hβ) (fun _ => (1:ℝ)) (BM.const 1) (N := N)
    simpa only [mul_one] using b
  have d0 (q) : 0 ≤ d q := direct_path_nonneg hβ p q
  have exteriorM : Measurable (pinnedTimeStripExterior p s t) := by
    apply measurable_pi_lambda
    intro i
    let node (j : Fin (N+1)) (q : Fin N → WilsonSlicePair a n) :=
      Fin.cons (α := fun _ => WilsonSlicePair a n) p q j
    have m (j) : Measurable (node j) := by
      induction j using Fin.cases with
      | zero => exact measurable_const
      | succ j => exact measurable_pi_apply j
    exact m i.1
  let f := fun z : Thread SUtwo a n × (Fin N → WilsonSlicePair a n) =>
    pinnedTimeStripAction β (pinnedStripRepaintPair z.1⁻¹ p) (pinnedStripRepaint z.1⁻¹ z.2) s t
  let pair := fun q : Fin N → WilsonSlicePair a n => (u q,q)
  have fc : Continuous f := transported_strip_action_continuous β p s t
  have pairM : Measurable pair := (Um.comp exteriorM).prodMk measurable_id
  have fb : BM f := by
    obtain ⟨C,hC⟩ := (isCompact_univ.image fc.abs).bddAbove
    exact ⟨fc.measurable,C,fun z => hC ⟨z,Set.mem_univ _,rfl⟩⟩
  have ab : BM A := by
    change BM (f ∘ pair)
    exact Replica.bm_comp (φ := pair) fb pairM
  have bb : BM B := gauge_leaf_pinned_strip_action_bm hβ pp s t
  exact projected_selected_log_action_le π pmb db (Replica.bm_comp db tpres.measurable) ab
    gb bb wb d0 w0
    (fun q => exchange_transported_pinned_strip_density hβ (u q) p q hst)
    (fun q => gauge_leaf_pinned_strip_log_density hβ pp q hst)
    (fun f fb => gauge_leaf_pinned_history_integral hβ N p f fb)
    (fun f fb => gauge_leaf_exterior_selected_strip_integral hβ s t p U Um f fb)



/-- Coverage may use a frame computed from the full temporal
exterior, with the selector and the deletion payments on the
physical quotient. -/
theorem gauge_leaf_exterior_exchange_from_aligned_cost {β : ℝ} (hβ : 0 ≤ β)
    {N : ℕ} (p : WilsonSlicePair a n) {s t : Fin N} (hst : s < t)
    (U : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} → WilsonSlicePair a n) →
      Thread SUtwo a n) (Um : Measurable U)
    {r : (Fin N → GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    {W : ({i : Fin (N+1) // ¬ (s.val < i.val ∧ i.val ≤ t.val)} →
      GaugeLeaf a n × GaugeLeaf a n) → ℝ}
    (rb : BM r) (WB : BM W) (r0 : ∀ q, 0 ≤ r q) (W0 : ∀ x, 0 ≤ W x)
    (sub : ∀ q, r q ≤ wilsonHistoryDensity (gaugeLeafPairRow hβ) (Prod.map gaugeLeaf gaugeLeaf p) q) :
    let μ := Measure.pi (fun _ : Fin N => (trans n SUtwo a).prod (trans n SUtwo a))
    let ν := Measure.pi (fun _ : Fin N => (gaugeLeafHaar a n).prod (gaugeLeafHaar a n))
    let π := fun q : Fin N → WilsonSlicePair a n => fun j =>
      Prod.map (gaugeLeaf (a := a) (n := n)) gaugeLeaf (q j)
    let pp := Prod.map gaugeLeaf gaugeLeaf p
    let d := wilsonHistoryDensity (N := N) (wilsonDirectPairRow β) p
    let g := wilsonHistoryDensity (N := N) (gaugeLeafPairRow hβ) pp
    let S := pairedPathStripExchange (X := GaugeLeaf a n) s t
    let w := W ∘ physicalStripExterior pp s t
    let u := fun q => U (pinnedTimeStripExterior p s t q)
    let A := fun q => pinnedTimeStripAction β (pinnedStripRepaintPair (u q)⁻¹ p)
      (pinnedStripRepaint (u q)⁻¹ q) s t
    let m := ∫ q, w q * g q ∂ν
    ∀ C : ℝ, 0 < m → (∫ q, d q * (w (π q) * A q) ∂μ) ≤ m * C →
      m * Real.exp (-(C + Real.exp (-1))) ≤
        (∫ q, w q * min (r q) (r (S q)) ∂ν) + 2 * ∫ q, w q * (g q - r q) ∂ν := by
  intro μ ν π pp d g S w u A m C hm cost
  have wb : BM w := Replica.bm_comp WB (physical_strip_exterior_measurable pp s t)
  have mono := gauge_leaf_selected_action_le_exterior_aligned hβ p hst U Um w wb
    (fun q => W0 (physicalStripExterior pp s t q))
  exact gauge_leaf_exterior_exchange_from_physical_mean hβ p hst rb WB r0 W0 sub C hm
    (mono.trans cost)




end
end Foundations.Substitutions.WilsonTick
