import Foundations.Substitutions.WilsonTick.CarrierLoss
import Foundations.Substitutions.WilsonTick.Replica
import Foundations.Substitutions.WilsonTick.LongStrip

/-! The linear probe left at the physical cut by a signed comparison
of two children of the same parent. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

lemma Ground.row_joint_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) :
    BM (fun q : X × X => rowDensity μ k h q.1 q.2) := by
  let w := fun q : X × X => rowDensity μ k h q.1 q.2
  have eq (q : X × X) : w q = k q.1 q.2 * h q.2 / (l * h q.1) := by
    unfold w rowDensity
    rw [ground.eigen]
  have meas : Measurable w := by
    rw [show w = (fun q => k q.1 q.2 * h q.2 / (l * h q.1)) from funext eq]
    exact (hk.meas.measurable.mul (ground.bm.1.comp measurable_snd)).div
      (measurable_const.mul (ground.bm.1.comp measurable_fst))
  obtain ⟨c, hc, low⟩ := ground.low
  obtain ⟨C, cap⟩ := ground.bm.2
  refine ⟨meas, C / (l * c), fun q => ?_⟩
  change |w q| ≤ _
  rw [eq, abs_div, abs_of_pos (mul_pos ground.lam_pos (ground.weight.pos q.1)), abs_mul]
  have hnum : |k q.1 q.2| * |h q.2| ≤ C :=
    (mul_le_of_le_one_left (abs_nonneg _) (hk.abs_le_one _ _)).trans (cap _)
  exact (div_le_div_of_nonneg_right hnum (mul_pos ground.lam_pos
    (ground.weight.pos q.1)).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg (h q.2)).trans (cap q.2))
        (mul_pos ground.lam_pos hc) (mul_le_mul_of_nonneg_left (low q.1) ground.lam_pos.le))

/-- Detailed balance retains the original ancestor as an intermediate
slice when a marked child is promoted to the new cut. -/
lemma Ground.row_balance {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (x y : X) :
    h x ^ 2 * rowDensity μ k h x y = h y ^ 2 * rowDensity μ k h y x := by
  unfold rowDensity
  rw [ground.eigen x, ground.eigen y, symm y x]
  field_simp [ground.lam_pos.ne', (ground.weight.pos x).ne', (ground.weight.pos y).ne']

/-- With the first child retained, average the antisymmetric part of the
comparison over the second child. The first argument is the old parent. -/
def probeAtParent (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (e : X × X × X → ℝ) (x y : X) : ℝ :=
  ∫ z, rowDensity μ k h x z * (e (x,y,z) - e (x,z,y)) ∂μ

/-- The cut probe is the signed conditional marginal, with the retained
child supplying the reversed row to its original parent. -/
def cutProbe (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (e : X × X × X → ℝ) (y : X) : ℝ :=
  ∫ x, rowDensity μ k h y x * probeAtParent μ k h e x y ∂μ

omit [Nonempty X] in
private lemma bm_parameter_integral (q : X × X → ℝ) (hq : BM q) :
    BM (fun x => ∫ y, q (x,y) ∂μ) := by
  obtain ⟨hm, C, hC⟩ := hq
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, C, fun x => ?_⟩
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => q (x,y)) (C := C)
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC (x,y))

private lemma Ground.parent_probe_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {e : X × X × X → ℝ} (he : BM e) :
    BM (fun q : X × X => probeAtParent μ k h e q.1 q.2) := by
  let term := fun q : (X × X) × X => rowDensity μ k h q.1.1 q.2 *
    (e (q.1.1,q.1.2,q.2) - e (q.1.1,q.2,q.1.2))
  have m₀ : Measurable (fun q : (X × X) × X => (q.1.1, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have m₁ : Measurable (fun q : (X × X) × X => (q.1.1, q.1.2, q.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have m₂ : Measurable (fun q : (X × X) × X => (q.1.1, q.2, q.1.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hterm : BM term :=
    (Replica.bm_comp (ground.row_joint_bm hk) m₀).mul
      ((Replica.bm_comp he m₁).sub (Replica.bm_comp he m₂))
  obtain ⟨hm, C, hC⟩ := hterm
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable, C, fun q => ?_⟩
  change |∫ z, term (q,z) ∂μ| ≤ C
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun z => term (q,z)) (C := C)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC (q,z))

theorem Ground.cut_probe_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {e : X × X × X → ℝ} (he : BM e) :
    BM (cutProbe μ k h e) :=
  bm_parameter_integral _ ((ground.row_joint_bm hk).mul
    (Replica.bm_comp (ground.parent_probe_bm hk he) measurable_swap))

private theorem Bounds.antisymmetric_parent_pairing (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) {e : X × X × X → ℝ} (he : BM e) (hf : BM f) (x : X) :
    (∫ y, ∫ z, rowDensity μ k h x y * rowDensity μ k h x z *
      e (x,y,z) * (f y - f z) ∂μ ∂μ) =
    ∫ y, rowDensity μ k h x y * f y * probeAtParent μ k h e x y ∂μ := by
  let w := rowDensity μ k h x
  have hw := hk.rowDensity_bm (μ := μ) hh.bm x
  have h1 : BM (fun q : X × X => e (x,q.1,q.2)) :=
    Replica.bm_comp he (measurable_const.prodMk measurable_id)
  have h2 : BM (fun q : X × X => e (x,q.2,q.1)) := Replica.bm_comp h1 measurable_swap
  have wl := Replica.bm_comp hw (measurable_fst : Measurable (Prod.fst : X × X → X))
  have wr := Replica.bm_comp hw (measurable_snd : Measurable (Prod.snd : X × X → X))
  have fl := Replica.bm_comp hf (measurable_fst : Measurable (Prod.fst : X × X → X))
  have fr := Replica.bm_comp hf (measurable_snd : Measurable (Prod.snd : X × X → X))
  have hA : Integrable (fun q : X × X => w q.1 * w q.2 * e (x,q.1,q.2) * f q.1) (μ.prod μ) :=
    (((wl.mul wr).mul h1).mul fl).int
  have hB : Integrable (fun q : X × X => w q.1 * w q.2 * e (x,q.1,q.2) * f q.2) (μ.prod μ) :=
    (((wl.mul wr).mul h1).mul fr).int
  have hC : Integrable (fun q : X × X => w q.1 * w q.2 * e (x,q.2,q.1) * f q.1) (μ.prod μ) :=
    (((wl.mul wr).mul h2).mul fl).int
  have hs : (∫ y, ∫ z, w y * w z * e (x,y,z) * f z ∂μ ∂μ) =
      ∫ y, ∫ z, w y * w z * e (x,z,y) * f y ∂μ ∂μ := by
    calc
      _ = ∫ z, ∫ y, w y * w z * e (x,y,z) * f z ∂μ ∂μ := integral_integral_swap hB
      _ = _ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun z => ?_
        apply integral_congr_ae
        refine Eventually.of_forall fun y => ?_
        ring
  have eq (y z : X) :
      w y * w z * e (x,y,z) * (f y - f z) =
        w y * w z * e (x,y,z) * f y - w y * w z * e (x,y,z) * f z := by ring
  change (∫ y, ∫ z, w y * w z * e (x,y,z) * (f y - f z) ∂μ ∂μ) = _
  simp_rw [eq]
  have sepAB := integral_prod _ (hA.sub hB)
  have sepAC := integral_prod _ (hA.sub hC)
  simp only [Pi.sub_apply] at sepAB sepAC
  rw [← sepAB, integral_sub hA hB, integral_prod _ hA,
    integral_prod _ hB, hs]
  rw [← integral_prod _ hA, ← integral_prod _ hC, ← integral_sub hA hC, sepAC]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  unfold probeAtParent
  change (∫ z, w y * w z * e (x,y,z) * f y - w y * w z * e (x,z,y) * f y ∂μ) =
    w y * f y * ∫ z, w z * (e (x,y,z) - e (x,z,y)) ∂μ
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change _ = w y * f y * (w z * (e (x,y,z) - e (x,z,y)))
  ring

/-- Every signed comparison of two actual descendants has an explicit
physical representative at the cut, with no arbitrary matching of rows. -/
theorem Ground.cut_probe_representation (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {e : X × X × X → ℝ} (he : BM e) (hf : BM f) :
    vac μ h (fun x => ∫ y, ∫ z, rowDensity μ k h x y * rowDensity μ k h x z *
      e (x,y,z) * (f y - f z) ∂μ ∂μ) =
    vac μ h (fun y => f y * cutProbe μ k h e y) := by
  let w := rowDensity μ k h
  let c := probeAtParent μ k h e
  simp_rw [hk.antisymmetric_parent_pairing ground.weight he hf]
  unfold vac
  congr 1
  have hpair : BM (fun q : X × X => h q.1 ^ 2 * (w q.1 q.2 * f q.2 * c q.1 q.2)) :=
    (Replica.bm_comp ground.sq_bm measurable_fst).mul
      (((ground.row_joint_bm hk).mul (Replica.bm_comp hf measurable_snd)).mul
        (ground.parent_probe_bm hk he))
  calc
    _ = ∫ x, ∫ y, h x ^ 2 * (w x y * f y * c x y) ∂μ ∂μ := by
      simp_rw [integral_const_mul]
      rfl
    _ = ∫ y, ∫ x, h x ^ 2 * (w x y * f y * c x y) ∂μ ∂μ :=
      integral_integral_swap hpair.int
    _ = _ := by
      unfold cutProbe
      simp_rw [← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change h x ^ 2 * w x y * f y * c x y = h y ^ 2 * f y * (w y x * c x y)
      rw [show h x ^ 2 * w x y * f y * c x y = (h x ^ 2 * w x y) * (f y * c x y) by ring,
        ground.row_balance symm x y]
      ring

/-- A selection on the retained ancestor becomes the coefficient (Pu)
of the child readout, together with the exact correction from the
other child. This keeps the selection on its original cut. -/
theorem Bounds.cut_probe_of_parent_selection (hk : Bounds k δ) {h b u : X → ℝ}
    (hh : Weight h) (hb : BM b) (hu : BM u) (y : X) :
    cutProbe μ k h (fun q => u q.1 * (b q.2.1 - b q.2.2)) y =
      2 * (b y * ratio μ k h u y -
        ratio μ k h (fun x => u x * ratio μ k h b x) y) := by
  let P := ratio μ k h
  let w := rowDensity μ k h
  have inner (x v : X) :
      probeAtParent μ k h (fun q => u q.1 * (b q.2.1 - b q.2.2)) x v =
        (2 * u x) * (b v - P b x) := by
    have eq (z : X) : w x z * (u x * (b v - b z) - u x * (b z - b v)) =
        (2 * u x) * (b v * w x z - w x z * b z) := by ring
    change (∫ z, w x z * (u x * (b v - b z) - u x * (b z - b v)) ∂μ) = _
    simp_rw [eq]
    rw [integral_const_mul, integral_sub (f := fun z => b v * w x z)
      (g := fun z => w x z * b z) ((hk.rowDensity_bm hh.bm x).int.const_mul _)
      (((hk.rowDensity_bm hh.bm x).mul hb).int), integral_const_mul,
      hk.rowDensity_one hh x, integral_rowDensity_mul, mul_one]
  unfold cutProbe
  simp_rw [inner]
  have eq (x : X) : w y x * ((2 * u x) * (b y - P b x)) =
      2 * (b y * (w y x * u x) - w y x * (u x * P b x)) := by ring
  change (∫ x, w y x * ((2 * u x) * (b y - P b x)) ∂μ) = _
  simp_rw [eq]
  rw [integral_const_mul, integral_sub (f := fun z => b y * (w y z * u z))
    (g := fun z => w y z * (u z * P b z)) (((hk.rowDensity_bm hh.bm y).mul hu).int.const_mul _)
    (((hk.rowDensity_bm hh.bm y).mul (hu.mul (hk.ratio_bm hh hb))).int), integral_const_mul,
    integral_rowDensity_mul, integral_rowDensity_mul]

/-- For the comparison given by a child observable itself, collapse at
the cut yields the two-tick defect operator. -/
theorem Bounds.cut_probe_of_difference (hk : Bounds k δ) {h b : X → ℝ}
    (hh : Weight h) (hb : BM b) (y : X) :
    cutProbe μ k h (fun q => b q.2.1 - b q.2.2) y =
      2 * (b y - ratio μ k h (ratio μ k h b) y) := by
  have one : ratio μ k h (fun _ => (1 : ℝ)) y = 1 := by
    rw [← integral_rowDensity_mul]
    simpa using hk.rowDensity_one (μ := μ) hh y
  simpa only [one_mul, one, mul_one] using
    hk.cut_probe_of_parent_selection (μ := μ) hh hb (BM.const 1) y

private theorem Bounds.row_average_abs (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) {C : ℝ} (bound : ∀ x, |f x| ≤ C) (x : X) :
    |∫ y, rowDensity μ k h x y * f y ∂μ| ≤ C := by
  rw [integral_rowDensity_mul]
  have h := hk.ratio_stays (μ := μ) hh hf (c := -C) (D := C+C)
    (fun y => (abs_le.mp (bound y)).1)
    (fun y => by linarith only [(abs_le.mp (bound y)).2]) x
  exact abs_le.mpr ⟨h.1, by linarith only [h.2]⟩

/-- Conditioning does not amplify a bounded comparison. The factor of
two comes only from antisymmetrizing the two children. -/
theorem Ground.cut_probe_bound (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (ground : Ground μ k l h) {e : X × X × X → ℝ} (he : BM e) {C : ℝ}
    (bound : ∀ q, |e q| ≤ C) (y : X) :
    |cutProbe μ k h e y| ≤ 2 * C := by
  have hp (x v : X) : |probeAtParent μ k h e x v| ≤ 2 * C := by
    unfold probeAtParent
    have h₁ : BM (fun z : X => e (x,v,z)) :=
      Replica.bm_comp he (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have h₂ : BM (fun z : X => e (x,z,v)) :=
      Replica.bm_comp he (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    exact hk.row_average_abs ground.weight (h₁.sub h₂)
      (fun z => (abs_sub _ _).trans (by linarith only [bound (x,v,z), bound (x,z,v)])) x
  have parentBM : BM (fun x => probeAtParent μ k h e x y) :=
    Replica.bm_comp (ground.parent_probe_bm hk he) (measurable_id.prodMk measurable_const)
  exact hk.row_average_abs ground.weight parentBM (fun x => hp x y) y

/-- Moving the representative forward is precisely the operation of
reading one further independent descendant on each branch. The comparison
keeps the old common ancestor and its two original children. -/
theorem Ground.cut_probe_one_transfer (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (ground : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {e : X × X × X → ℝ} (he : BM e) (hf : BM f) :
    vac μ h (fun u => f u * ratio μ k h (cutProbe μ k h e) u) =
      vac μ h (fun x => ∫ y, ∫ z,
        rowDensity μ k h x y * rowDensity μ k h x z * e (x,y,z) *
          ((∫ u, rowDensity μ k h y u * f u ∂μ) -
           (∫ v, rowDensity μ k h z v * f v ∂μ)) ∂μ ∂μ) := by
  rw [ground.vacuum_pair_reverse hk symm hf (ground.cut_probe_bm hk he)]
  simp_rw [integral_rowDensity_mul]
  have h := ground.cut_probe_representation hk symm he (hk.ratio_bm (μ := μ) ground.weight hf)
  rw [h]
  congr 1
  exact funext fun u => mul_comm _ _

/-- Exact row matching after integrating both draws. -/
theorem min_replica_product_bounds {p q : X → ℝ} (hp : BM p) (hq : BM q)
    (pn : ∫ x, p x ∂μ = 1) (qn : ∫ x, q x ∂μ = 1)
    {c : ℝ} (floor : ∀ x y, c * (p x * q y) ≤ min (p x * q y) (p y * q x)) :
    c ≤ (∫ x, ∫ y, min (p x * q y) (p y * q x) ∂μ ∂μ) ∧
      (∫ x, ∫ y, min (p x * q y) (p y * q x) ∂μ ∂μ) ≤ 1 := by
  let w := fun u : X × X => p u.1 * q u.2
  let cross := fun u : X × X => p u.2 * q u.1
  let both := fun u : X × X => min (w u) (cross u)
  have hw : BM w := (Replica.bm_comp hp measurable_fst).mul (Replica.bm_comp hq measurable_snd)
  have hc : BM cross := Replica.bm_comp hw measurable_swap
  have hi : Integrable both (μ.prod μ) := hw.int.inf hc.int
  have norm : (∫ u, w u ∂(μ.prod μ)) = 1 := by
    unfold w
    rw [integral_prod_mul, pn, qn, mul_one]
  have eq := integral_prod both hi
  change (∫ u, both u ∂(μ.prod μ)) = ∫ x, ∫ y, min (p x * q y) (p y * q x) ∂μ ∂μ at eq
  rw [← eq]
  constructor
  · have h := integral_mono (hw.int.const_mul c) hi (fun u => floor u.1 u.2)
    rwa [integral_const_mul, norm, mul_one] at h
  · exact (integral_mono hi hw.int (fun _ => min_le_left _ _)).trans_eq norm

/-- Measurability and boundedness of the overlap of two normalized rows. -/
theorem replica_product_overlap_bm (w : X → X → ℝ)
    (row : BM (fun q : X × X => w q.1 q.2))
    (row0 : ∀ x y, 0 ≤ w x y) (row1 : ∀ x, ∫ y, w x y ∂μ = 1) :
    BM (fun p : X × X =>
      ∫ U, ∫ V, min (w p.1 U * w p.2 V) (w p.1 V * w p.2 U) ∂μ ∂μ) := by
  let S := X
  let direct (q : (S × S) × (S × S)) := w q.1.1 q.2.1 * w q.1.2 q.2.2
  let cross (q : (S × S) × (S × S)) := w q.1.1 q.2.2 * w q.1.2 q.2.1
  have m (r s : S × S → S) (hr : Measurable r) (hs : Measurable s) :
      BM (fun q : (S × S) × (S × S) => w (r q.1) (s q.2)) :=
    Replica.bm_comp row ((hr.comp measurable_fst).prodMk (hs.comp measurable_snd))
  have hdir : BM direct :=
    (m Prod.fst Prod.fst measurable_fst measurable_fst).mul
      (m Prod.snd Prod.snd measurable_snd measurable_snd)
  have hcross : BM cross :=
    (m Prod.fst Prod.snd measurable_fst measurable_snd).mul
      (m Prod.snd Prod.fst measurable_snd measurable_fst)
  let both (q : (S × S) × (S × S)) := min (direct q) (cross q)
  have hm : Measurable both := hdir.1.min hcross.1
  have eval (p : S × S) : BM (fun q : S × S => direct (p,q)) :=
    Replica.bm_comp hdir (measurable_const.prodMk measurable_id)
  have eval' (p : S × S) : BM (fun q : S × S => cross (p,q)) :=
    Replica.bm_comp hcross (measurable_const.prodMk measurable_id)
  have eq (p : S × S) : (∫ U, ∫ V, min (w p.1 U * w p.2 V) (w p.1 V * w p.2 U) ∂μ ∂μ) = ∫ q, both (p,q) ∂(μ.prod μ) :=
    (integral_prod _ (((eval p).int (μ := μ.prod μ)).inf ((eval' p).int (μ := μ.prod μ)))).symm
  refine ⟨?_, 1, ?_⟩
  · simp_rw [eq]
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · intro p
    change |(∫ U, ∫ V, min (w p.1 U * w p.2 V) (w p.1 V * w p.2 U) ∂μ ∂μ)| ≤ 1
    rw [eq]
    have pos : 0 ≤ ∫ q, both (p,q) ∂(μ.prod μ) := integral_nonneg fun q =>
      le_min (mul_nonneg (row0 _ _) (row0 _ _)) (mul_nonneg (row0 _ _) (row0 _ _))
    rw [abs_of_nonneg pos]
    calc
      _ ≤ ∫ q, direct (p,q) ∂(μ.prod μ) :=
        integral_mono (((eval p).int (μ := μ.prod μ)).inf ((eval' p).int (μ := μ.prod μ))) ((eval p).int (μ := μ.prod μ)) (fun _ => min_le_left _ _)
      _ = 1 := by
        change (∫ q : X × X, w p.1 q.1 * w p.2 q.2 ∂(μ.prod μ)) = 1
        rw [integral_prod_mul, row1, row1, mul_one]


end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open Orient
open scoped Quaternion

noncomputable section

variable {G : Gauge} {n : Side} {a : Axis} {β : ℝ}

/-- The physical probe for the vacuum-normalized Wilson transfer. -/
theorem heat_cut_probe (hβ : 0 ≤ β) {f : Leaf G a n → ℝ}
    {e : Leaf G a n × Leaf G a n × Leaf G a n → ℝ} (he : BM e) (hf : BM f) :
    let μ := trans n G a
    let k := heatR a β
    let h := top μ k
    vac μ h (fun x => ∫ y, ∫ z,
      rowDensity μ k h x y * rowDensity μ k h x z * e (x,y,z) * (f y - f z) ∂μ ∂μ) =
      vac μ h (fun y => f y * cutProbe μ k h e y) :=
  (heat_ground hβ).cut_probe_representation (slab_bounds hβ) (heatR_symm a β) he hf

/-- The accepted part of a real seam exchange. The exponential is the
actual crossed-to-original density ratio in the common temporal frame. -/
def seamAcceptance (β : ℝ) (Y Z U V : Leaf SUtwo a n) : ℝ :=
  min 1 (Real.exp (-β * stripContact Y Z U V))

/-- Both orders of the seam pay exactly the same accepted probability
mass. The comparison can be inserted into either history. -/
theorem accepted_seam_mass {β : ℝ} (hβ : 0 ≤ β) (Y Z U V : Leaf SUtwo a n) :
    seamAcceptance β Y Z U V * (temporalRow β Y U * temporalRow β Z V) =
      min (temporalRow β Y U * temporalRow β Z V) (temporalRow β Y V * temporalRow β Z U) := by
  have row0 (X W : Leaf SUtwo a n) : 0 ≤ temporalRow β X W := by
    unfold temporalRow temporalWeight kin evenPart
    have g := heat_ground (a := a) (n := n) (G := SUtwo) hβ
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (g.weight.pos W).le)) (temporalNormalizer_pos hβ X).le
  unfold seamAcceptance
  rw [temporal_cross_cost β Y Z U V]
  rcases le_total 1 (Real.exp (-β * stripContact Y Z U V)) with he | he
  · rw [min_eq_left he, one_mul, min_eq_left]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (mul_nonneg (row0 _ _) (row0 _ _))
  · rw [min_eq_right he, min_eq_right]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right he (mul_nonneg (row0 _ _) (row0 _ _))

/-- Geometry on the edited part of a seam supplies a matching floor
regardless of the untouched volume. -/
theorem seam_acceptance_floor {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (Y Z U V : Leaf SUtwo a n)
    (budget : |stripContact Y Z U V| ≤ B) :
    Real.exp (-β * B) ≤ seamAcceptance β Y Z U V := by
  apply le_min
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hB)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_abs_self _ |>.trans budget)
      (neg_nonpos.mpr hβ))

/-- The retained matching probability when both continuations of a
seam are drawn from their actual normalized temporal rows. -/
def seamOverlap (β : ℝ) (Y Z : Leaf SUtwo a n) : ℝ :=
  ∫ U, ∫ V, min (temporalRow β Y U * temporalRow β Z V)
    (temporalRow β Y V * temporalRow β Z U) ∂trans n SUtwo a ∂trans n SUtwo a

theorem seam_overlap_symm (β : ℝ) (Y Z : Leaf SUtwo a n) :
    seamOverlap β Y Z = seamOverlap β Z Y := by
  unfold seamOverlap
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun V => ?_
  change min (temporalRow β Y U * temporalRow β Z V) (temporalRow β Y V * temporalRow β Z U) =
    min (temporalRow β Z U * temporalRow β Y V) (temporalRow β Z V * temporalRow β Y U)
  rw [mul_comm (temporalRow β Z U), mul_comm (temporalRow β Z V), min_comm]

theorem seam_overlap_bm {β : ℝ} (hβ : 0 ≤ β) :
    BM (fun q : Leaf SUtwo a n × Leaf SUtwo a n => seamOverlap β q.1 q.2) := by
  let μ := trans n SUtwo a
  let w := temporalRow β (a := a) (n := n)
  let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
  let h := top μ (heatR a β)
  have ground : Ground μ K (lam μ (heatR a β)) h := temporal_kernel_ground hβ
  have hk : Bounds K (Real.exp (-β * slabRange a n)) := temporal_kernel_bounds hβ
  have wEq (X Y : Leaf SUtwo a n) : w X Y = rowDensity μ K h X Y := temporal_row_ground_density β X Y
  refine replica_product_overlap_bm (μ := μ) w ?_ ?_ (temporal_row_normalized hβ)
  · simp_rw [wEq]
    exact ground.row_joint_bm hk
  · intro X Y
    rw [wEq]
    exact hk.rowDensity_nonneg ground.weight X Y

/-- A uniform price for a seam passes to its actual integrated overlap.
The lower bound is independent of any choice of the auxiliary children. -/
theorem seam_overlap_bounds {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (Y Z : Leaf SUtwo a n)
    (budget : ∀ U V, |stripContact Y Z U V| ≤ B) :
    Real.exp (-β * B) ≤ seamOverlap β Y Z ∧ seamOverlap β Y Z ≤ 1 := by
  let μ := trans n SUtwo a
  let w := temporalRow β (a := a) (n := n)
  let K := fun X Y : Leaf SUtwo a n => Slice.weight a β X Y 1
  let h := top μ (heatR a β)
  have ground : Ground μ K (lam μ (heatR a β)) h := temporal_kernel_ground hβ
  have hk : Bounds K (Real.exp (-β * slabRange a n)) := temporal_kernel_bounds hβ
  have wEq (X : Leaf SUtwo a n) : w X = rowDensity μ K h X := by
    exact funext (temporal_row_ground_density β X)
  have row_bm (X : Leaf SUtwo a n) : BM (w X) := by
    rw [wEq]
    exact hk.rowDensity_bm (μ := μ) ground.bm X
  have row_one (X : Leaf SUtwo a n) : ∫ V, w X V ∂μ = 1 := temporal_row_normalized hβ X
  have row0 (X V : Leaf SUtwo a n) : 0 ≤ w X V := by
    rw [wEq]
    exact hk.rowDensity_nonneg ground.weight X V
  apply min_replica_product_bounds (μ := μ) (row_bm Y) (row_bm Z) (row_one Y) (row_one Z)
  intro U V
  change Real.exp (-β * B) * (temporalRow β Y U * temporalRow β Z V) ≤
    min (temporalRow β Y U * temporalRow β Z V) (temporalRow β Y V * temporalRow β Z U)
  rw [← accepted_seam_mass hβ Y Z U V]
  exact mul_le_mul_of_nonneg_right (seam_acceptance_floor hβ hB Y Z U V (budget U V))
    (mul_nonneg (row0 _ _) (row0 _ _))

/-- An edit restricted to a named set of links pays only the
disagreement in that set, even when every future link can vary. -/
theorem seam_overlap_local_edit {β r : ℝ} (hβ : 0 ≤ β)
    (Y Z : Leaf SUtwo a n) (B : Finset (Tile a n))
    (same : ∀ j, j ∉ B → Y j = Z j)
    (small : β * (∑ j ∈ B, ‖(lift (Y j) : ℍ[ℝ]) - (lift (Z j) : ℍ[ℝ])‖) ≤ r) :
    Real.exp (-2 * r) ≤ seamOverlap β Y Z := by
  classical
  let d (j : Tile a n) := ‖(lift (Y j) : ℍ[ℝ]) - (lift (Z j) : ℍ[ℝ])‖
  have hB : 0 ≤ 2 * ∑ j ∈ B, d j := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hob (U V : Leaf SUtwo a n) : |stripContact Y Z U V| ≤ 2 * ∑ j ∈ B, d j := by
    refine (strip_contact_bound Y Z U V).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_sdiff (Finset.subset_univ B)]
    have empty : (∑ j ∈ Finset.univ \ B,
      d j * ‖(lift (U j) : ℍ[ℝ]) - (lift (V j) : ℍ[ℝ])‖) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [d, same j (Finset.mem_sdiff.mp hj).2]
    change (∑ j ∈ Finset.univ \ B, d j * ‖(lift (U j) : ℍ[ℝ]) - (lift (V j) : ℍ[ℝ])‖) +
      (∑ j ∈ B, d j * ‖(lift (U j) : ℍ[ℝ]) - (lift (V j) : ℍ[ℝ])‖) ≤ ∑ j ∈ B, 2 * d j
    rw [empty, zero_add]
    apply Finset.sum_le_sum
    intro j _
    have h := norm_sub_le (lift (U j) : ℍ[ℝ]) (lift (V j) : ℍ[ℝ])
    rw [lift_norm, lift_norm, one_add_one_eq_two] at h
    rw [mul_comm (2 : ℝ) (d j)]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  refine (Real.exp_le_exp.mpr ?_).trans (seam_overlap_bounds hβ hB Y Z hob).1
  linarith only [small]

/-- A realized comparison restricted to the accepted part of a future
seam. Its parent selection stays fixed when the two children are exchanged. -/
def acceptedComparison (β : ℝ) (u b : Leaf SUtwo a n → ℝ)
    (q : Leaf SUtwo a n × Leaf SUtwo a n × Leaf SUtwo a n) : ℝ :=
  u q.1 * seamOverlap β q.2.1 q.2.2 * (b q.2.1 - b q.2.2)

theorem accepted_comparison_bm {β : ℝ} (hβ : 0 ≤ β) {u b : Leaf SUtwo a n → ℝ}
    (hu : BM u) (hb : BM b) : BM (acceptedComparison β u b) :=
  ((Replica.bm_comp hu measurable_fst).mul
    (Replica.bm_comp (seam_overlap_bm hβ) measurable_snd)).mul
    ((Replica.bm_comp hb (measurable_fst.comp measurable_snd)).sub
      (Replica.bm_comp hb (measurable_snd.comp measurable_snd)))

theorem accepted_comparison_antisymm (β : ℝ) (u b : Leaf SUtwo a n → ℝ)
    (X Y Z : Leaf SUtwo a n) :
    acceptedComparison β u b (X,Z,Y) = -acceptedComparison β u b (X,Y,Z) := by
  unfold acceptedComparison
  rw [seam_overlap_symm β Z Y]
  ring

/-- The accepted strip comparison leaves a weighted child difference
on the cut, averaged over the actual reversed parent and its sibling. -/
theorem accepted_comparison_cut (β : ℝ)
    (u b : Leaf SUtwo a n → ℝ) (Y : Leaf SUtwo a n) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let K := fun V W => Slice.weight a β V W 1
    cutProbe μ K h (acceptedComparison β u b) Y =
      2 * ∫ X, ∫ Z, temporalRow β Y X * temporalRow β X Z *
        (u X * seamOverlap β Y Z * (b Y - b Z)) ∂μ ∂μ := by
  intro μ k h K
  have e (X Z : Leaf SUtwo a n) : rowDensity μ K h X Z = temporalRow β X Z :=
    (temporal_row_ground_density β X Z).symm
  unfold cutProbe probeAtParent
  simp_rw [e]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun X => ?_
  change temporalRow β Y X *
    (∫ Z, temporalRow β X Z *
      (acceptedComparison β u b (X,Y,Z) - acceptedComparison β u b (X,Z,Y)) ∂μ) =
    2 * ∫ Z, temporalRow β Y X * temporalRow β X Z *
      (u X * seamOverlap β Y Z * (b Y - b Z)) ∂μ
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun Z => ?_
  dsimp only
  rw [accepted_comparison_antisymm β u b X Y Z]
  unfold acceptedComparison
  ring

/-- The actual return comparison enters the vacuum pairing as the
signed descendant difference, with its original parent selection. -/
theorem temporal_accepted_comparison_pairing {β : ℝ} (hβ : 0 ≤ β)
    {u b f : Leaf SUtwo a n → ℝ} (hu : BM u) (hb : BM b) (hf : BM f) :
    let μ := trans n SUtwo a
    let k := heatR (G := SUtwo) (n := n) a β
    let h := top μ k
    let K := fun V W => Slice.weight a β V W 1
    vac μ h (fun Y => f Y * cutProbe μ K h (acceptedComparison β u b) Y) =
      vac μ h (fun X => ∫ Y, ∫ Z, temporalRow β X Y * temporalRow β X Z *
        (u X * seamOverlap β Y Z * (b Y - b Z)) * (f Y - f Z) ∂μ ∂μ) := by
  intro μ k h K
  have g : Ground μ K (lam μ k) h := temporal_kernel_ground hβ
  have hk : Bounds K (Real.exp (-β * slabRange a n)) := temporal_kernel_bounds hβ
  have symm (Y Z : Leaf SUtwo a n) : K Y Z = K Z Y := by
    change Slice.weight a β Y Z 1 = Slice.weight a β Z Y 1
    simpa only [inv_one] using (Slice.weight_reflect a β Y Z 1).symm
  have e := (g.cut_probe_representation hk symm (accepted_comparison_bm hβ hu hb) hf).symm
  have rows (Y Z : Leaf SUtwo a n) : rowDensity μ K h Y Z = temporalRow β Y Z :=
    (temporal_row_ground_density β Y Z).symm
  simpa only [rows, acceptedComparison] using e

end

end Foundations.Substitutions.WilsonTick
