import Foundations.Substitutions.WilsonTick.RavelSpatialDrop

/-! # Reflection Gram form for arbitrary spatial superpositions -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}
  {ι : Type*} [Fintype ι]

structure SlicePacket (l : ℕ+) (ι : Type*) where
  point : ι → Site l
  spatial : ∀ i, point i timeAxis = 0
  weight : ι → ℝ

namespace SlicePacket
variable (P : SlicePacket l ι)

def corr (μ : Measure (Configuration g l)) (n : ℕ) :=
  ∑ i, ∑ j, P.weight i * P.weight j *
    sliceTwo μ 0 (P.point i - P.point j + tsite l n)

def obs (μ : Measure (Configuration g l)) (k : ℕ) (X : PosLink (l := l) h → g.image) :=
  ∑ i, P.weight i * placedRead μ (P.point i + tsite l k) X

theorem obs_cont (μ : Measure (Configuration g l)) (k : ℕ) :
    Continuous (P.obs (h := h) μ k) :=
  continuous_finsetSum _ fun _ _ => (placedRead_continuous _ _).const_mul _

variable (haar : Measure g.image) [IsProbabilityMeasure haar]
    (hl : l.val = 2*h) (hh : 2 ≤ h)

theorem corr_symm {n : ℕ} (hn : n ≤ l.val) :
    P.corr (wilsonLaw g l β haar) (l.val-n) = P.corr (wilsonLaw g l β haar) n := by
  unfold corr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (P.weight j) (P.weight i)]
  congr 1
  have e : tsite l (l.val-n) = -tsite l n := by
    funext a
    by_cases ha : a = timeAxis
    · subst a
      simp only [tsite,Pi.single_eq_same,Pi.neg_apply,Nat.cast_sub hn,
        ZMod.natCast_self,zero_sub]
    · simp [tsite,ha]
  rw [e, show P.point j - P.point i + -tsite l n = -(P.point i - P.point j + tsite l n)
    by abel,sliceTwo_comm]
  simpa only [neg_add_cancel,zero_add] using (sliceTwo_shift (β := β) haar (-(P.point i-P.point j+tsite l n)) 0
    (P.point i-P.point j+tsite l n)).symm

omit [Fintype ι] in
include hl hh in
theorem point_entry (i j : ι) {k m : ℕ} (hk : 1 ≤ k) (hk' : k+2 ≤ h) (hm : 1 ≤ m) (hm' : m+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (placedRead (h := h) μ (P.point i + tsite l k)) (placedRead μ (P.point j + tsite l m)) =
      sliceTwo μ 0 (P.point i - P.point j + tsite l (k+m+1)) := by
  intro μ
  let x := fun i => P.point i + tsite l k
  let y := fun j => P.point j + tsite l m
  have tx (i) : siteTime (x i) = k := by
    unfold x siteTime
    rw [Pi.add_apply,P.spatial,zero_add]
    exact siteTime_tsite (by omega)
  have ty (j) : siteTime (y j) = m := by
    unfold y siteTime
    rw [Pi.add_apply,P.spatial,zero_add]
    exact siteTime_tsite (by omega)
  let X := fun i => placedRead (h := h) μ (x i)
  let Y := fun i => placedRead (h := h) μ (y i)
  have e (i j : ι) : reflForm μ (X i) (Y j) =
      sliceTwo μ 0 (P.point i - P.point j + tsite l (k+m+1)) := by
    have eq : P.point i - P.point j + tsite l (k+m+1) + reflSite (y j) = x i := by
      funext a
      by_cases ha : a = timeAxis
      · subst a
        simp only [x,y,Pi.add_apply,Pi.sub_apply,tsite,Pi.single_eq_same,
          reflSite_time,P.spatial]
        push_cast
        ring
      · simp [x,y,reflSite_space _ ha,tsite,ha]
    unfold X Y
    rw [reflect_placed (β := β) hl hh haar (x := x i) (y := y j) (by rw [tx]; exact hk)
      (by rw [tx]; exact hk') (by rw [ty]; exact hm) (by rw [ty]; exact hm'),sliceTwo_comm]
    simpa only [zero_add,eq] using sliceTwo_shift (β := β) haar 0
      (P.point i-P.point j+tsite l (k+m+1)) (reflSite (y j))
  exact e i j

theorem weighted_form (μ : Measure (Configuration g l)) [IsFiniteMeasure μ]
    (X Y : ι → (PosLink (l := l) h → g.image) → ℝ)
    (hx : ∀ i, Continuous (X i)) (hy : ∀ i, Continuous (Y i)) (w : ι → ℝ) :
    reflForm μ (fun U => ∑ i, w i * X i U) (fun U => ∑ j, w j * Y j U) =
      ∑ i, ∑ j, w i * w j * reflForm μ (X i) (Y j) := by
  let f := fun i U => w i * X i U
  let q := fun j U => w j * Y j U
  have a (i j : ι) : Integrable (fun U : Configuration g l =>
      f i (posPart U) * q j (mirPart U)) μ :=
    reflForm_integrable μ ((hx i).const_mul (w i)) ((hy j).const_mul (w j))
  have eq (i j : ι) : reflForm μ (f i) (q j) = w i * w j * reflForm μ (X i) (Y j) := by
    unfold reflForm
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun U => by dsimp only [f,q]; ring
  simp_rw [← eq]
  unfold reflForm
  change (∫ U, (∑ i, f i (posPart U)) * (∑ j, q j (mirPart U)) ∂μ) = _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => a i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => a i j

include hl hh in
theorem obs_pair {k m : ℕ} (hk : 1 ≤ k) (hk' : k+2 ≤ h) (hm : 1 ≤ m) (hm' : m+2 ≤ h) :
    let μ := wilsonLaw g l β haar
    reflForm μ (P.obs (h := h) μ k) (P.obs μ m) = P.corr μ (k+m+1) := by
  intro μ
  let x := fun i => P.point i + tsite l k
  let y := fun j => P.point j + tsite l m
  let X := fun i => placedRead (h := h) μ (x i)
  let Y := fun i => placedRead (h := h) μ (y i)
  have e (i j : ι) : reflForm μ (X i) (Y j) =
      sliceTwo μ 0 (P.point i - P.point j + tsite l (k+m+1)) :=
    P.point_entry haar hl hh i j hk hk' hm hm'
  have hx (i : ι) : Continuous (X i) := placedRead_continuous _ _
  have hy (j : ι) : Continuous (Y j) := placedRead_continuous _ _
  exact (weighted_form μ X Y hx hy P.weight).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (P.weight i * P.weight j * ·) (e i j))

end SlicePacket
end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.SlicePacket.obs_pair
