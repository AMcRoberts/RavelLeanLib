import Foundations.Substitutions.WilsonTick.CarrierProbe
import Foundations.Substitutions.WilsonTick.FieldContinuumGaugeOrbit

/-! Signed end cancellation for the even-time Wilson strip. -/

namespace Foundations.Substitutions.WilsonTick.Doeblin

open MeasureTheory Filter
open scoped Topology

noncomputable section

variable {X : Type*} [MeasurableSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ] {k : X → X → ℝ} {δ : ℝ}

private theorem bm_sum {ι : Type*} (s : Finset ι) {b : ι → X → ℝ}
    (hb : ∀ j ∈ s, BM (b j)) : BM (fun x => ∑ j ∈ s, b j x) := by
  classical
  have add {u v : X → ℝ} (hu : BM u) (hv : BM v) : BM (fun x => u x + v x) := by
    obtain ⟨A, hA⟩ := hu.2
    obtain ⟨B, hB⟩ := hv.2
    exact ⟨hu.1.add hv.1, A+B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩
  induction s using Finset.induction_on with
  | empty => simpa using (BM.const (X := X) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact add (hb j (Finset.mem_insert_self _ _)) (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))

private theorem Bounds.iterate_ratio_bm (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (j : ℕ) : BM (((ratio μ k h)^[j]) f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hk.ratio_bm hh ih

private theorem Bounds.ratio_sum (hk : Bounds k δ) {h : X → ℝ} (hh : Weight h)
    {ι : Type*} (s : Finset ι) {b : ι → X → ℝ} (hb : ∀ j ∈ s, BM (b j)) (x : X) :
    ratio μ k h (fun y => ∑ j ∈ s, b j y) x = ∑ j ∈ s, ratio μ k h (b j) x := by
  simp_rw [← integral_rowDensity_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun j hj => ((hk.rowDensity_bm (μ := μ) hh.bm x).mul (hb j hj)).int)

private theorem Ground.vacuum_sum_mul {l : ℝ} {h u : X → ℝ}
    (hh : Ground μ k l h) (hu : BM u) {ι : Type*} (s : Finset ι)
    {b : ι → X → ℝ} (hb : ∀ j ∈ s, BM (b j)) :
    vac μ h (fun x => (∑ j ∈ s, b j x) * u x) =
      ∑ j ∈ s, vac μ h (fun x => b j x * u x) := by
  unfold vac
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s (fun j hj => (hh.sq_bm.mul ((hb j hj).mul hu)).int), Finset.sum_div]

/-- The primitive retains every even-time contribution of the strip. -/
def evenStripPrimitive (P : (X → ℝ) → X → ℝ) (f : X → ℝ) (N : ℕ) : X → ℝ :=
  fun x => ∑ j ∈ Finset.range N, (P^[2*j]) f x

theorem Bounds.even_strip_endpoint (hk : Bounds k δ) {h f : X → ℝ}
    (hh : Weight h) (hf : BM f) (N : ℕ) (x : X) :
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    b x - P (P b) x = f x - (P^[2*N]) f x := by
  intro P b
  have bm (j : ℕ) : BM ((P^[j]) f) := hk.iterate_ratio_bm hh hf j
  have advance (j : ℕ) : P ((P^[j]) f) = (P^[j+1]) f := by
    rw [Function.iterate_succ_apply']
  have first : P b = fun y => ∑ j ∈ Finset.range N, (P^[2*j+1]) f y := by
    funext y
    exact (hk.ratio_sum hh _ (fun j _ => bm (2*j)) y).trans
      (Finset.sum_congr rfl fun j _ => congrFun (advance (2*j)) y)
  rw [first]
  change (∑ j ∈ Finset.range N, (P^[2*j]) f x) -
      P (fun y => ∑ j ∈ Finset.range N, (P^[2*j+1]) f y) x =
    f x - (P^[2*N]) f x
  have second : P (fun y => ∑ j ∈ Finset.range N, (P^[2*j+1]) f y) x =
      ∑ j ∈ Finset.range N, P ((P^[2*j+1]) f) x :=
    hk.ratio_sum hh _ (fun j _ => bm (2*j+1)) x
  rw [second]
  simp_rw [advance]
  let t (j : ℕ) := (P^[2*j]) f x
  have shift (j : ℕ) : (P^[2*j+1+1]) f x = t (j+1) := by
    simp only [t, Nat.mul_add, Nat.mul_one]
  simp_rw [shift]
  change (∑ j ∈ Finset.range N, t j) - (∑ j ∈ Finset.range N, t (j+1)) = t 0 - t N
  have head := Finset.sum_range_succ' t N
  have tail := Finset.sum_range_succ t N
  linarith only [head, tail]

/-- Squaring the actual sibling difference gives the positive strip
covariance with the remaining far collar subtracted exactly. -/
theorem Ground.vacuum_even_strip_loss (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (N : ℕ) :
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    let c (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    vac μ h (replicaLoss μ k h b) =
      2 * ((∑ j ∈ Finset.range N, c j) - ∑ j ∈ Finset.range N, c (N+j)) := by
  intro P b c
  have bm (u : X → ℝ) (hu : BM u) (j : ℕ) : BM ((P^[j]) u) :=
    hk.iterate_ratio_bm hh.weight hu j
  have hb : BM b := bm_sum _ (fun j _ => bm f hf (2*j))
  have hpb : BM (P b) := hk.ratio_bm hh.weight hb
  have commute (j : ℕ) (u v : X → ℝ) (hu : BM u) (hv : BM v) :
      vac μ h (fun x => (P^[j]) u x * v x) =
        vac μ h (fun x => u x * (P^[j]) v x) := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have rev := hh.vacuum_pair_reverse hk symm hv (bm u hu j)
      change vac μ h (fun x => v x * P ((P^[j]) u) x) =
        vac μ h (fun x => (P^[j]) u x * P v x) at rev
      rw [show (fun x => P ((P^[j]) u) x * v x) =
          (fun x => v x * P ((P^[j]) u) x) from funext (fun _ => mul_comm _ _),
        rev, ih (P v) (hk.ratio_bm hh.weight hv), ← Function.iterate_succ_apply]
  have reverse := hh.vacuum_pair_reverse hk symm hb hpb
  have loss := hh.vacuum_replica_loss hk symm hb
  change vac μ h (replicaLoss μ k h b) =
    2 * (vac μ h (fun x => b x * b x) - vac μ h (fun x => P b x ^ 2)) at loss
  rw [loss, show vac μ h (fun x => P b x ^ 2) = vac μ h (fun x => b x * P (P b) x) by
    simpa only [pow_two] using reverse.symm]
  have diff (u v : X → ℝ) (hu : BM u) (hv : BM v) :
      vac μ h (fun x => b x * u x) - vac μ h (fun x => b x * v x) =
        vac μ h (fun x => b x * (u x - v x)) := by
    unfold vac
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => h x ^ 2 * (b x * u x))
      (g := fun x => h x ^ 2 * (b x * v x))
      (hh.sq_bm.mul (hb.mul hu)).int (hh.sq_bm.mul (hb.mul hv)).int, sub_div]
  rw [diff b (P (P b)) hb (hk.ratio_bm hh.weight hpb)]
  have endpoint (x : X) : b x - P (P b) x = f x - (P^[2*N]) f x :=
    hk.even_strip_endpoint hh.weight hf N x
  simp_rw [endpoint]
  rw [← diff f ((P^[2*N]) f) hf (bm f hf (2*N))]
  change 2 * (vac μ h (fun x => (∑ j ∈ Finset.range N, (P^[2*j]) f x) * f x) -
      vac μ h (fun x => (∑ j ∈ Finset.range N, (P^[2*j]) f x) * (P^[2*N]) f x)) = _
  rw [hh.vacuum_sum_mul hf _ (fun j _ => bm f hf (2*j)),
    hh.vacuum_sum_mul (bm f hf (2*N)) _ (fun j _ => bm f hf (2*j))]
  congr 1
  have first (j : ℕ) : vac μ h (fun x => (P^[2*j]) f x * f x) = c j :=
    commute (2*j) f f hf hf
  have last (j : ℕ) : vac μ h (fun x => (P^[2*j]) f x * (P^[2*N]) f x) = c (N+j) := by
    rw [commute (2*j) f ((P^[2*N]) f) hf (bm f hf (2*N))]
    unfold c
    rw [show 2*(N+j) = 2*j+2*N by omega, Function.iterate_add_apply]
  simp_rw [first, last]

private def siblingWeight (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (q : X × X × X) : ℝ :=
  h q.1 ^ 2 * (rowDensity μ k h q.1 q.2.1 * rowDensity μ k h q.1 q.2.2)

/-- Expectation on the retained ancestor and its two independent actual children. -/
def siblingMean (μ : Measure X) (k : X → X → ℝ) (h : X → ℝ)
    (e : X × X × X → ℝ) : ℝ :=
  (∫ q, siblingWeight μ k h q * e q ∂μ.prod (μ.prod μ)) /
    ∫ x, h x ^ 2 ∂μ

private theorem Ground.sibling_weight_bm (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (hh : Ground μ k l h) : BM (siblingWeight μ k h) := by
  have left : Measurable (fun q : X × X × X => (q.1,q.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have right : Measurable (fun q : X × X × X => (q.1,q.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact (Replica.bm_comp hh.sq_bm measurable_fst).mul
    ((Replica.bm_comp (hh.row_joint_bm hk) left).mul
      (Replica.bm_comp (hh.row_joint_bm hk) right))

private theorem Ground.sibling_mean_eq (hk : Bounds k δ) {l : ℝ} {h : X → ℝ}
    (hh : Ground μ k l h) {e : X × X × X → ℝ} (he : BM e) :
    siblingMean μ k h e = vac μ h (fun x => ∫ y, ∫ z,
      rowDensity μ k h x y * rowDensity μ k h x z * e (x,y,z) ∂μ ∂μ) := by
  let w := rowDensity μ k h
  let F (q : X × X × X) := siblingWeight μ k h q * e q
  have bm : BM F := (hh.sibling_weight_bm hk).mul he
  unfold siblingMean vac
  change (∫ q, F q ∂μ.prod (μ.prod μ)) / _ = _
  rw [integral_prod F bm.int]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    have hFx : BM (fun q : X × X => F (x,q)) :=
      Replica.bm_comp bm (measurable_const.prodMk measurable_id)
    change (∫ q, F (x,q) ∂μ.prod μ) =
      h x ^ 2 * (∫ y, ∫ z, w x y * w x z * e (x,y,z) ∂μ ∂μ)
    rw [integral_prod _ hFx.int, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by
      change (∫ z, F (x,y,z) ∂μ) = h x ^ 2 * ∫ z, w x y * w x z * e (x,y,z) ∂μ
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        change h x ^ 2 * (w x y * w x z) * e (x,y,z) =
          h x ^ 2 * (w x y * w x z * e (x,y,z))
        ring

/-- The signed comparison pays against the squared response of the same
sibling pair. The square is taken only after the common cut cancels. -/
theorem Ground.cut_probe_young (hk : Bounds k δ) {l : ℝ} {h b : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x)
    {e : X × X × X → ℝ} (he : BM e) (hb : BM b)
    {η : ℝ} (hη : 0 < η) :
    vac μ h (fun y => b y * cutProbe μ k h e y) ≤
      siblingMean μ k h (fun q => e q ^ 2) / (2*η) +
        η / 2 * vac μ h (replicaLoss μ k h b) := by
  let d (q : X × X × X) := b q.2.1 - b q.2.2
  let W := siblingWeight μ k h
  let ν := μ.prod (μ.prod μ)
  have dB : BM d :=
    (Replica.bm_comp hb (measurable_fst.comp measurable_snd)).sub
      (Replica.bm_comp hb (measurable_snd.comp measurable_snd))
  have wb : BM W := hh.sibling_weight_bm hk
  have loadB : BM (fun q => e q ^ 2) := by simpa only [pow_two] using he.mul he
  have lossB : BM (fun q => d q ^ 2) := by simpa only [pow_two] using dB.mul dB
  have loss : siblingMean μ k h (fun q => d q ^ 2) = vac μ h (replicaLoss μ k h b) :=
    hh.sibling_mean_eq hk lossB
  have pairing : siblingMean μ k h (fun q => e q * d q) =
      vac μ h (fun y => b y * cutProbe μ k h e y) := by
    rw [hh.sibling_mean_eq hk (he.mul dB)]
    simpa only [d, mul_assoc] using hh.cut_probe_representation hk symm he hb
  rw [← pairing, ← loss]
  let c (q : X × X × X) := W q * (e q * d q)
  let u (q : X × X × X) := W q * e q ^ 2
  let v (q : X × X × X) := W q * d q ^ 2
  have uI : Integrable u ν := by
    simpa only [u, mul_assoc] using (wb.mul loadB).int (μ := ν)
  have vI : Integrable v ν := by
    simpa only [v, mul_assoc] using (wb.mul lossB).int (μ := ν)
  have cI : Integrable c ν := (wb.mul (he.mul dB)).int
  have pt (q : X × X × X) : c q ≤ (2*η)⁻¹ * u q + (η/2) * v q := by
    have w0 : 0 ≤ W q :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (hk.rowDensity_nonneg hh.weight _ _)
        (hk.rowDensity_nonneg hh.weight _ _))
    have h0 : e q * d q ≤ (2*η)⁻¹ * e q ^ 2 + (η/2) * d q ^ 2 := by
      have hs := sq_nonneg (e q - η * d q)
      rw [← div_le_div_iff_of_pos_right (show 0 < 2 * η by positivity)] at hs
      field_simp [hη.ne'] at hs ⊢
      nlinarith only [hs]
    have hp := mul_le_mul_of_nonneg_left h0 w0
    exact hp.trans_eq (by dsimp only [u, v]; ring)
  have bound := integral_mono cI ((uI.const_mul _).add (vI.const_mul _)) pt
  simp only [Pi.add_apply] at bound
  rw [integral_add (uI.const_mul _) (vI.const_mul _), integral_const_mul,
    integral_const_mul] at bound
  unfold siblingMean
  change (∫ q, c q ∂ν) / _ ≤ (∫ q, u q ∂ν) / _ / (2*η) +
    η / 2 * ((∫ q, v q ∂ν) / _)
  calc
    _ ≤ ((2*η)⁻¹ * (∫ q, u q ∂ν) + (η/2) * (∫ q, v q ∂ν)) /
        ∫ x, h x ^ 2 ∂μ := div_le_div_of_nonneg_right bound hh.sq_int_pos.le
    _ = _ := by ring

/-- The same two physical children account for the positive covariance
sum once. A witnessed signed comparison leaves only its squared
load and the end-collar remainder in the estimate. -/
theorem Ground.even_strip_budget (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    {e : X × X × X → ℝ} (he : BM e) {a : ℝ} (ha : 0 < a) (D : ℝ) (N : ℕ) :
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let L := siblingMean μ k h (fun q => e q ^ 2)
    a * (∑ j ∈ Finset.range N, C j) ≤
      vac μ h (fun x => b x * cutProbe μ k h e x) + D →
    a * (∑ j ∈ Finset.range N, C j) ≤ 2 * (L/a + D) := by
  intro P b C L signed
  have bm (j : ℕ) : BM ((P^[j]) f) := hk.iterate_ratio_bm hh.weight hf j
  have hb : BM b := bm_sum _ (fun j _ => bm (2*j))
  have pos (j : ℕ) : 0 ≤ C j := by
    unfold C
    have e := hh.vacuum_even_moment hk symm hf j
    change C j = vac μ h (fun x => (P^[j]) f x * (P^[j]) f x) at e
    change 0 ≤ C j
    rw [e]
    unfold vac
    exact div_nonneg (integral_nonneg (fun x => mul_nonneg (sq_nonneg _)
      (mul_self_nonneg _))) hh.sq_int_pos.le
  have loss := hh.vacuum_even_strip_loss hk symm hf N
  change vac μ h (replicaLoss μ k h b) =
    2 * ((∑ j ∈ Finset.range N, C j) - ∑ j ∈ Finset.range N, C (N+j)) at loss
  have young := hh.cut_probe_young hk symm he hb (η := a/2) (by positivity)
  change vac μ h (fun y => b y * cutProbe μ k h e y) ≤
    L / (2*(a/2)) + (a/2)/2 * vac μ h (replicaLoss μ k h b) at young
  have endNonneg : 0 ≤ ∑ j ∈ Finset.range N, C (N+j) :=
    Finset.sum_nonneg fun j _ => pos (N+j)
  rw [loss, show 2*(a/2) = a by ring] at young
  nlinarith only [signed, young, mul_nonneg ha.le endNonneg]

private theorem Ground.even_covariance_antitone (hk : Bounds k δ) {l : ℝ}
    {h f : X → ℝ} (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) :
    let P := ratio μ k h
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    Antitone C := by
  intro P C
  have even (j : ℕ) : C j = vac μ h (fun x => (P^[j]) f x * (P^[j]) f x) :=
    hh.vacuum_even_moment hk symm hf j
  have bm (j : ℕ) : BM ((P^[j]) f) := hk.iterate_ratio_bm hh.weight hf j
  apply antitone_nat_of_succ_le
  intro j
  have loss := hh.vacuum_replica_loss hk symm (bm j)
  have nonneg : 0 ≤ vac μ h (replicaLoss μ k h ((P^[j]) f)) := by
    unfold vac
    refine div_nonneg (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) ?_))
      hh.sq_int_pos.le
    exact integral_nonneg (fun y => integral_nonneg (fun z =>
      mul_nonneg (mul_nonneg (hk.rowDensity_nonneg hh.weight x y)
        (hk.rowDensity_nonneg hh.weight x z)) (sq_nonneg _)))
  rw [even, even, Function.iterate_succ_apply']
  change vac μ h (fun x => P ((P^[j]) f) x * P ((P^[j]) f) x) ≤ _
  simp only [pow_two] at loss
  linarith only [loss, nonneg]

/-- The covariance sum bounds the survival at the far cut of the same strip. -/
theorem Ground.even_strip_blocked_loss (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    {e : X × X × X → ℝ} (he : BM e) {a : ℝ} (ha : 0 < a) (D : ℝ)
    {N : ℕ} (hN : 0 < N) :
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let L := siblingMean μ k h (fun q => e q ^ 2)
    a * (∑ j ∈ Finset.range N, C j) ≤
      vac μ h (fun x => b x * cutProbe μ k h e x) + D →
    C (N-1) ≤ 2 * (L/a + D) / (a*N) := by
  intro P b C L signed
  have budget := hh.even_strip_budget hk symm hf he ha D N
  change a * (∑ j ∈ Finset.range N, C j) ≤
    vac μ h (fun x => b x * cutProbe μ k h e x) + D →
    a * (∑ j ∈ Finset.range N, C j) ≤ 2 * (L/a+D) at budget
  have decay : Antitone C := hh.even_covariance_antitone hk symm hf
  have sum : (N : ℝ) * C (N-1) ≤ ∑ j ∈ Finset.range N, C j := by
    simpa using (Finset.sum_le_sum (s := Finset.range N) (f := fun _ => C (N-1))
      (g := C) fun j hj => decay (by have := Finset.mem_range.mp hj; omega))
  apply (le_div_iff₀ (mul_pos ha (Nat.cast_pos.mpr hN))).mpr
  rw [mul_comm (C (N-1)), mul_assoc]
  exact (mul_le_mul_of_nonneg_left sum ha.le).trans (budget signed)

/-- The unmarked exchange has an explicit far-end term, which must be
paid by the physical return comparison in a uniform estimate. -/
theorem Ground.even_strip_canonical_comparison (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f) (N : ℕ) :
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let e (q : X × X × X) := b q.2.1 - b q.2.2
    let load := siblingMean μ k h (fun q => e q ^ 2)
    vac μ h (fun x => b x * cutProbe μ k h e x) = load ∧
      load/2 + (∑ j ∈ Finset.range N, C (N+j)) = ∑ j ∈ Finset.range N, C j := by
  intro P b C e load
  have bm (j : ℕ) : BM ((P^[j]) f) := hk.iterate_ratio_bm hh.weight hf j
  have hb : BM b := bm_sum _ (fun j _ => bm (2*j))
  have he : BM e :=
    (Replica.bm_comp hb (measurable_fst.comp measurable_snd)).sub
      (Replica.bm_comp hb (measurable_snd.comp measurable_snd))
  have he2 : BM (fun q => e q ^ 2) := by
    simpa only [pow_two] using he.mul he
  have pay : load = vac μ h (replicaLoss μ k h b) := hh.sibling_mean_eq hk he2
  constructor
  · rw [pay]
    have comp := (hh.cut_probe_representation hk symm he hb).symm
    unfold replicaLoss
    simpa only [e, pow_two, mul_assoc] using comp
  · have loss := hh.vacuum_even_strip_loss hk symm hf N
    change vac μ h (replicaLoss μ k h b) =
      2 * ((∑ j ∈ Finset.range N, C j) - ∑ j ∈ Finset.range N, C (N+j)) at loss
    linarith only [loss, pay]

/-- Send the strip length to infinity at the fixed cutoff. The
far collar vanishes by finite-cutoff mixing, leaving the full
integrated covariance as half the limiting sibling charge. -/
theorem Ground.even_strip_loss_limit (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    (center : vac μ h f = 0) :
    let P := ratio μ k h
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let loss (N : ℕ) := vac μ h (replicaLoss μ k h (evenStripPrimitive P f N))
    Summable C ∧ Tendsto loss atTop (𝓝 (2 * ∑' j, C j)) := by
  intro P C loss
  obtain ⟨F, hF⟩ := hf.2
  have dlo : 0 ≤ 1-δ := sub_nonneg.mpr
    ((hk.low (Classical.arbitrary X) (Classical.arbitrary X)).trans (hk.high _ _))
  have dhi : 1-δ < 1 := by linarith only [hk.pos]
  have geo : Summable (fun j : ℕ => ((1-δ)^2)^j) :=
    summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith only [dlo, dhi, hk.pos])
  let K := vac μ h (fun x => |f x|) * (F+F)
  have hs : Summable C := by
    apply (geo.mul_left K).of_norm_bounded
    intro j
    have e := hk.vacuum_cov hh symm hf hf (c := -F) (D := F+F)
      (fun x => (abs_le.mp (hF x)).1)
      (fun x => by linarith only [(abs_le.mp (hF x)).2]) (2*j)
    rw [center, mul_zero, sub_zero, pow_mul] at e
    rw [Real.norm_eq_abs]
    exact e.trans_eq (by dsimp only [K]; ring)
  refine ⟨hs, ?_⟩
  let S := ∑' j, C j
  let prefixSum (N : ℕ) := ∑ j ∈ Finset.range N, C j
  have pLim : Tendsto prefixSum atTop (𝓝 S) := hs.hasSum.tendsto_sum_nat
  have dLim : Tendsto (fun N => prefixSum (N+N)) atTop (𝓝 S) :=
    pLim.comp (tendsto_atTop_mono (fun N : ℕ => Nat.le_add_right N N) tendsto_id)
  have limit := (pLim.const_mul 4).sub (dLim.const_mul 2)
  rw [show 4*S-2*S = 2*S by ring] at limit
  apply limit.congr
  intro N
  have ident := hh.vacuum_even_strip_loss hk symm hf N
  change loss N = 2 * (prefixSum N - ∑ j ∈ Finset.range N, C (N+j)) at ident
  have sum : prefixSum (N+N) = prefixSum N + ∑ j ∈ Finset.range N, C (N+j) :=
    Finset.sum_range_add C N N
  change 4 * prefixSum N - 2 * prefixSum (N+N) = loss N
  linarith only [ident, sum]

/-- A uniform physical price on the signed sibling charge passes
to the full covariance sum without using a uniform mixing rate. -/
theorem Ground.integrated_even_covariance_le (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    (center : vac μ h f = 0) (a B : ℝ) :
    let P := ratio μ k h
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let loss (N : ℕ) := vac μ h (replicaLoss μ k h (evenStripPrimitive P f N))
    (∀ N, a * loss N ≤ B) → a * (∑' j, C j) ≤ B/2 := by
  intro P C loss pay
  have lim := (hh.even_strip_loss_limit hk symm hf center).2
  change Tendsto loss atTop (𝓝 (2 * ∑' j, C j)) at lim
  have le := le_of_tendsto' (lim.const_mul a) pay
  linarith only [le]

/-- A charge bound at every strip length yields a physical block loss.
Finite-cutoff mixing is used only to remove the far collar. -/
theorem Ground.even_strip_blocked_loss_from_charge (hk : Bounds k δ) {l : ℝ} {h f : X → ℝ}
    (hh : Ground μ k l h) (symm : ∀ x y, k x y = k y x) (hf : BM f)
    (center : vac μ h f = 0) {a : ℝ} (ha : 0 < a) (B : ℝ) {N : ℕ} (hN : 0 < N) :
    let P := ratio μ k h
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let loss (M : ℕ) := vac μ h (replicaLoss μ k h (evenStripPrimitive P f M))
    (∀ M, a * loss M ≤ B * C 0) → C (N-1) ≤ B * C 0 / (2*a*N) := by
  intro P C loss pay
  have hs : Summable C := (hh.even_strip_loss_limit hk symm hf center).1
  have limit : a * (∑' j, C j) ≤ B * C 0 / 2 :=
    hh.integrated_even_covariance_le hk symm hf center a (B*C 0) pay
  have nonneg (j : ℕ) : 0 ≤ C j := by
    have e : C j = vac μ h (fun x => (P^[j]) f x * (P^[j]) f x) :=
      hh.vacuum_even_moment hk symm hf j
    rw [e]
    unfold vac
    exact div_nonneg (integral_nonneg (fun x => mul_nonneg (sq_nonneg _)
      (mul_self_nonneg _))) hh.sq_int_pos.le
  have decay : Antitone C := hh.even_covariance_antitone hk symm hf
  have sum : (N : ℝ) * C (N-1) ≤ ∑ j ∈ Finset.range N, C j := by
    simpa using (Finset.sum_le_sum (s := Finset.range N) (f := fun _ => C (N-1))
      (g := C) fun j hj => decay (by have := Finset.mem_range.mp hj; omega))
  have le := (mul_le_mul_of_nonneg_left
    (sum.trans (hs.sum_le_tsum (Finset.range N) (fun j _ => nonneg j))) ha.le).trans limit
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) ha) (Nat.cast_pos.mpr hN))).mpr
  linarith only [le]

end

end Foundations.Substitutions.WilsonTick.Doeblin

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice Doeblin

noncomputable section

variable {a : Axis} {n : Side}

/-- Physical-time loss on the gauge-quotient law from a signed
end comparison and its squared charge on the original sibling law. -/
theorem gauge_leaf_signed_strip_loss {β : ℝ} (hβ : 0 ≤ β) {f : GaugeLeaf a n → ℝ}
    (hf : BM f) {e : GaugeLeaf a n × GaugeLeaf a n × GaugeLeaf a n → ℝ} (he : BM e)
    {s : ℝ} (hs : 0 < s) (D : ℝ) {N : ℕ} (hN : 0 < N) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ k h
    let b := evenStripPrimitive P f N
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let L := siblingMean μ k h (fun q => e q ^ 2)
    s * (∑ j ∈ Finset.range N, C j) ≤
      vac μ h (fun x => b x * cutProbe μ k h e x) + D →
    C (N-1) ≤ 2 * (L/s + D) / (s*N) :=
  (gauge_leaf_ground_normalized hβ).even_strip_blocked_loss
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) hf he hs D hN

/-- Long-strip reduction on the physical gauge quotient, with the clock
kept in the charge estimate when the cutoff varies. -/
theorem gauge_leaf_signed_strip_loss_from_charge {β : ℝ} (hβ : 0 ≤ β)
    {f : GaugeLeaf a n → ℝ} (hf : BM f)
    (center : vac (gaugeLeafHaar a n) (gaugeLeafGround hβ) f = 0)
    {s : ℝ} (hs : 0 < s) (B : ℝ) {N : ℕ} (hN : 0 < N) :
    let μ := gaugeLeafHaar a n
    let k := gaugeLeafHeat (a := a) (n := n) β
    let h := gaugeLeafGround (a := a) (n := n) hβ
    let P := ratio μ k h
    let C (j : ℕ) := vac μ h (fun x => f x * (P^[2*j]) f x)
    let loss (M : ℕ) := vac μ h (replicaLoss μ k h (evenStripPrimitive P f M))
    (∀ M, s * loss M ≤ B * C 0) → C (N-1) ≤ B * C 0 / (2*s*N) :=
  (gauge_leaf_ground_normalized hβ).even_strip_blocked_loss_from_charge
    (gauge_leaf_heat_bounds hβ) (gauge_leaf_heat_symm β) hf center hs B hN

end

end Foundations.Substitutions.WilsonTick
