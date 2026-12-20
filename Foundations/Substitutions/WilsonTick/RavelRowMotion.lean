import Foundations.Substitutions.WilsonTick.RavelTemporalBill

/-! # Propagating a weighted energy estimate across two complete time rows -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

structure WeightedBound (μ : Measure (Configuration g l)) (β : ℝ)
    (F f : Configuration g l → ℝ) (b : ℝ) : Prop where
  cont : Continuous f
  bound : β * (∫ U, f U * F U ∂μ) ≤ b

namespace WeightedBound
variable {μ : Measure (Configuration g l)} [IsProbabilityMeasure μ]
  {β a b : ℝ} {F f k : Configuration g l → ℝ}

theorem add (hf : WeightedBound μ β F f a) (hk : WeightedBound μ β F k b)
    (hc : Continuous F) : WeightedBound μ β F (fun U => f U + k U) (a+b) := by
  refine ⟨hf.cont.add hk.cont,?_⟩
  have i : Integrable (fun U => f U * F U) μ := wilsonRealInt (hf.cont.mul hc)
  have j : Integrable (fun U => k U * F U) μ := wilsonRealInt (hk.cont.mul hc)
  simp_rw [add_mul]
  rw [integral_add i j,mul_add]
  exact add_le_add hf.bound hk.bound

omit [IsProbabilityMeasure μ] in
theorem scale (hf : WeightedBound μ β F f a) {c : ℝ} (h : 0 ≤ c) :
    WeightedBound μ β F (fun U => c * f U) (c*a) := by
  refine ⟨hf.cont.const_mul _,?_⟩
  simp_rw [mul_assoc c,integral_const_mul,mul_left_comm β c]
  exact mul_le_mul_of_nonneg_left hf.bound h

theorem smaller (hf : WeightedBound μ β F f a) (hc : Continuous F) (hn : ∀ U, 0 ≤ F U)
    (hb : 0 ≤ β) (ck : Continuous k) (le : ∀ U, k U ≤ f U) (cost : a ≤ b) :
    WeightedBound μ β F k b := by
  refine ⟨ck,le_trans ?_ (hf.bound.trans cost)⟩
  exact mul_le_mul_of_nonneg_left (integral_mono (wilsonRealInt (ck.mul hc))
    (wilsonRealInt (hf.cont.mul hc)) (fun U => mul_le_mul_of_nonneg_right (le U) (hn U))) hb

theorem total (hc : Continuous F) (S : Finset Axis) (f : Axis → Configuration g l → ℝ)
    (h : ∀ i ∈ S, WeightedBound μ β F (f i) a) :
    WeightedBound μ β F (fun U => ∑ i ∈ S, f i U) (S.card * a) := by
  refine ⟨continuous_finsetSum _ fun i hi => (h i hi).cont,?_⟩
  have hi (i) (m : i ∈ S) : Integrable (fun U => f i U * F U) μ :=
    wilsonRealInt ((h i m).cont.mul hc)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i m => (h i m).bound).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

end WeightedBound

private theorem spatial_pay (x : Site l) (i j : Axis) (hi : i ≠ timeAxis) (hj : j ≠ timeAxis)
    (U : Configuration g l) : rawPrice x i j U ≤ symE x U := by
  have pos (y : Site l) : 0 ≤ temporalE y U := Finset.sum_nonneg fun _ _ => by
    split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _
  have ordered (a b : Axis) (lt : a < b) (ne : b ≠ timeAxis) : rawPrice x a b U ≤ symE x U := by
    let d : Directions := ⟨(a,b),lt⟩
    have h := Finset.single_le_sum (f := fun q : Directions =>
      if q.val.2 = timeAxis then 0 else plaqEnergy x q U)
      (fun _ _ => by split_ifs <;> first | exact le_rfl | exact plaqEnergy_nonneg _ _ _) (Finset.mem_univ d)
    rw [if_neg (show d.val.2 ≠ timeAxis from ne)] at h
    exact h.trans (le_add_of_nonneg_right (div_nonneg (add_nonneg (pos _) (pos _)) (by norm_num)))
  rcases lt_trichotomy i j with le|e|le
  · exact ordered i j le hj
  · subst j
    have eq : plaquette U x i i = 1 := by unfold plaquette; group
    rw [rawPrice,eq]
    exact (gaugeCore g).price_one.trans_le (symE_nonnegative _ _)
  · rw [raw_flip]; exact ordered j i le hi

private theorem cube_step (U : Configuration g l) (x : Site l) (i j : Axis) :
    rawPrice x i j U ≤ 5 * (rawPrice (x+Pi.single j 1) i timeAxis U +
      rawPrice x j timeAxis U + rawPrice (x+Pi.single i 1) j timeAxis U +
      rawPrice x i timeAxis U + rawPrice (x+eT l) i j U) := by
  let G := gaugeCore g
  have h := five_faces G _ _ _ _ _ _ (cube_closure U x i j timeAxis)
  have eq (a b c) : G.price (transportedFace U x a b c) =
      G.price (plaquette U (x+Pi.single a 1) b c) := G.price_conj _ _
  rw [eq,eq,eq] at h
  exact h

section Rows
variable {μ : Measure (Configuration g l)} [IsProbabilityMeasure μ]
  {β : ℝ} {F : Configuration g l → ℝ} (cf : Continuous F) (nn : ∀ U, 0 ≤ F U)
  (hb : 0 ≤ β)

def SpatialRow (μ : Measure (Configuration g l)) (β : ℝ) (F : Configuration g l → ℝ)
    (t : ℕ) (a : ℝ) :=
  ∀ x : Site l, siteTime x = t → ∀ i j : Axis, i ≠ timeAxis → j ≠ timeAxis →
    WeightedBound μ β F (rawPrice x i j) a

def TimeRow (μ : Measure (Configuration g l)) (β : ℝ) (F : Configuration g l → ℝ)
    (t : ℕ) (a : ℝ) :=
  ∀ x : Site l, siteTime x = t → ∀ i : Axis, i ≠ timeAxis →
    WeightedBound μ β F (rawPrice x i timeAxis) a

include cf nn hb in
theorem pull_spatial {t : ℕ} (fit : t+1 < l.val) {a b : ℝ}
    (time : TimeRow μ β F t a) (next : SpatialRow μ β F (t+1) b) :
    SpatialRow μ β F t (5 * (a+a+a+a+b)) := by
  intro x hx i j hi hj
  have ti := time (x+Pi.single i 1) ((siteTime_add_space _ hi).trans hx) j hj
  have tj := time (x+Pi.single j 1) ((siteTime_add_space _ hj).trans hx) i hi
  have e : siteTime (x+eT l) = t+1 := by rw [siteTime_add_time,hx,Nat.mod_eq_of_lt fit]
  have H := ((((tj.add (time x hx j hj) cf).add ti cf).add (time x hx i hi) cf).add
    (next _ e i j hi hj) cf).scale (by norm_num : (0:ℝ) ≤ 5)
  exact H.smaller cf nn hb (raw_cont _ _ _) (fun U => cube_step U x i j) le_rfl

include cf nn hb in
theorem first_rows (fit : 2 < l.val) {M : ℝ} (lim : ∀ x : Site l, siteTime x = 2 →
    WeightedBound μ β F (symE x) M) :
    TimeRow μ β F 1 (2*M) ∧ SpatialRow μ β F 1 (5*(2*M+2*M+2*M+2*M+M)) := by
  have a : TimeRow μ β F 1 (2*M) := by
    intro x hx i hi
    have ht : siteTime (x+eT l) = 2 := by rw [siteTime_add_time,hx,Nat.mod_eq_of_lt fit]
    exact ((lim _ ht).scale (by norm_num : (0:ℝ) ≤ 2)).smaller cf nn hb (raw_cont _ _ _)
      (fun U => back_pay x i ((by decide : ∀ a : Axis, a ≠ timeAxis → a < timeAxis) i hi) U) le_rfl
  refine ⟨a,pull_spatial cf nn hb fit a ?_⟩
  intro x hx i j hi hj
  exact (lim x hx).smaller cf nn hb (raw_cont _ _ _) (spatial_pay x i j hi hj) le_rfl


include cf nn hb in
theorem pull_time {M : ℝ} (mp : 0 ≤ M) (fit : 2 < l.val)
    (lim : ∀ x : Site l, siteTime x = 2 → WeightedBound μ β F (symE x) M)
    (force : ∀ x : Site l, siteTime x = 1 → ∀ i : Axis,
      WeightedBound μ β F (fun U => ‖curvatureDivergence (x,i) U‖^2) (6*M))
    (trans : ∀ x d, WeightedBound μ β F (transverseCharge x d) M) :
    TimeRow μ β F 0 (10000*M) := by
  obtain ⟨tm,sp⟩ := first_rows cf nn hb fit lim
  intro x hx i hi
  let y := x+eT l
  have hy : siteTime y = 1 := by unfold y; rw [siteTime_add_time,hx,Nat.mod_eq_of_lt (by omega)]
  have side : WeightedBound μ β F (sidePrice y i) (270*M) := by
    let J := Finset.univ.erase timeAxis
    have per (j : Axis) (hj : j ∈ J) : WeightedBound μ β F
        (fun U => rawPrice y i j U + rawPrice (y-Pi.single j 1) i j U)
        (5*(2*M+2*M+2*M+2*M+M)+5*(2*M+2*M+2*M+2*M+M)) := by
      have ne := (Finset.mem_erase.mp hj).1
      have ht : siteTime (y-Pi.single j 1) = 1 := by
        rw [← siteTime_add_space (y-Pi.single j 1) ne,sub_add_cancel,hy]
      exact (sp y hy i j hi ne).add (sp _ ht i j hi ne) cf
    have b := WeightedBound.total cf J _ per
    have card : J.card = 3 := by
      rw [show J = Finset.univ.erase timeAxis from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _]
    rw [card] at b
    refine ⟨b.cont,b.bound.trans_eq ?_⟩
    push_cast
    ring
  have lt := (by decide : ∀ a : Axis, a ≠ timeAxis → a < timeAxis) i hi
  have a := (tm y hy i hi).scale (by norm_num : (0:ℝ) ≤ 8)
  have b := side.scale (by norm_num : (0:ℝ) ≤ 64)
  have c := (force y hy i).scale (by norm_num : (0:ℝ) ≤ 2)
  have d := trans x ⟨(i,timeAxis),lt⟩
  have total := (((a.add b cf).add c cf).add d cf).scale (by norm_num : (0:ℝ) ≤ 1/2)
  refine total.smaller cf nn hb (raw_cont _ _ _) (fun U => ?_) (by linarith)
  have e := temporal_bill x i lt U
  dsimp only at e
  change rawPrice x i timeAxis U ≤ (1/2)*(8 * rawPrice y i timeAxis U + 64 * sidePrice y i U +
    2 * ‖curvatureDivergence (y,i) U‖^2 + transverseCharge x ⟨(i,timeAxis),lt⟩ U)
  unfold y
  linarith

include cf nn hb in
theorem boundary_pull {M : ℝ} (mp : 0 ≤ M) (fit : 2 < l.val)
    (lim : ∀ x : Site l, siteTime x = 2 → WeightedBound μ β F (symE x) M)
    (force : ∀ x : Site l, siteTime x = 1 → ∀ i : Axis,
      WeightedBound μ β F (fun U => ‖curvatureDivergence (x,i) U‖^2) (6*M))
    (trans : ∀ x d, WeightedBound μ β F (transverseCharge x d) M) :
    WeightedBound μ β F (plaqEnergy 0 baseFace) (210000*M) := by
  have t := pull_time cf nn hb mp fit lim force trans
  have sp := (first_rows cf nn hb fit lim).2
  have a := pull_spatial cf nn hb (by omega : 0+1 < l.val) t sp 0
    (by simp [siteTime]) 0 1 (by decide) (by decide)
  exact ⟨a.cont,a.bound.trans (by linarith)⟩

end Rows
end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.boundary_pull
