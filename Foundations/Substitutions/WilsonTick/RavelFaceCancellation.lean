import Foundations.Substitutions.WilsonTick.RavelAxisEscape

/-! # Cancellation in the original reflection form at the selected time slice -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

def placedFaceRead (μ : Measure (Configuration g l)) (t : ℕ) (f : Directions)
    (X : PosLink (l := l) h → g.image) :=
  centeredFace μ (tsite l t) f (recon X 1 1)

def remainingFaces (μ : Measure (Configuration g l)) (t : ℕ) (f : Directions)
    (X : PosLink (l := l) h → g.image) :=
  2 * sliceObs μ t X - placedFaceRead μ t f X

theorem reflection_cancel (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hb : 0 ≤ β)
    (t : ℕ) (f : Directions) (ht : 1 ≤ t) (fit : t+2 ≤ h) {δ : ℝ} (hd : 0 < δ) :
    let μ := wilsonLaw g l β haar
    let X := placedFaceRead (h := h) μ t f
    let Y := remainingFaces (h := h) μ t f
    let A := facePair μ 0 (tsite l (2*t+1+faceStep f)) f f
    4 * |sliceF μ (2*t+1)| < δ^2 * |A| →
      0 < A ∧ reflForm μ X X = A ∧ |reflForm μ X Y + A| ≤ δ * A := by
  intro μ X Y A small
  let S := sliceObs (h := h) μ t
  have cx : Continuous X := ((plaqEnergy_continuous _ _).comp
    (recon_continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))).sub
      continuous_const
  have cs : Continuous S := sliceObs_continuous _ _
  have a : reflForm μ X X = A := reflected_face_diagonal (β := β) haar hl hh f ht fit
  have s : reflForm μ S S = sliceF μ (2*t+1) := by
    rw [two_mul]
    exact reflForm_slices hl hh haar ht fit ht fit
  have nn : 0 ≤ A := a ▸ reflForm_self_nonneg hl hh hb haar cx
  rw [abs_of_nonneg nn] at small
  have ap : 0 < A := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) small) (sq_nonneg _)
  have b := reflForm_cs hl hh hb haar cx cs
  rw [wilson_reflForm_symm (β := β) hl hh haar cs cx,a,s] at b
  have e : reflForm μ X Y = 2*reflForm μ X S - A := by
    rw [← a]
    unfold reflForm
    rw [← integral_const_mul,← integral_sub ((reflForm_integrable μ cx cs).const_mul _)
      (reflForm_integrable μ cx cx)]
    apply integral_congr_ae
    filter_upwards with U
    change X (posPart U) * (2*S (mirPart U) - X (mirPart U)) = _
    ring
  refine ⟨ap,a,?_⟩
  rw [e,sub_add_cancel]
  apply (sq_le_sq₀ (abs_nonneg _) (mul_pos hd ap).le).mp
  rw [sq_abs]
  have v := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_abs_self (sliceF μ (2*t+1))) (by norm_num : (0:ℝ) ≤ 4)).trans
      small.le) nn
  linarith

variable {slope : ℝ} {N p : ℕ}

theorem face_scale_cap {T : ℝ}
    (cap : ∀ p d, axisCharge g slope N p d timeAxis ≤ T)
    {t j : ℕ} (hj : 8 ≤ j) (hi : 2*t+1 ≤ (p+1)*(N+2)+1)
    {f : Directions} (eq : j = 2*t+1+faceStep f) :
    let C := ravelWilsonFamily g slope
    let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
    stripWidth N j ^ 8 * (traceNormalization g slope N ^ 2 * |sliceF μ (2*t+1)|) ≤ 256*T := by
  intro C μ
  let l := ravelLattice g slope N p
  let d := tsite l (2*t+1)
  have hstep : faceStep f ≤ 1 := by unfold faceStep; split <;> omega
  have hl : l.val = 2*((p+1)*(N+2)) := ravel_lattice_even slope N p
  have he : (d timeAxis).val = 2*t+1 := siteTime_tsite (by omega)
  have le : j ≤ 2 * axisTicks d timeAxis := by
    unfold axisTicks
    rw [he]
    omega
  have wid : stripWidth N j ≤ 2*stripWidth N (axisTicks d timeAxis) := by
    unfold stripWidth
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),← mul_div_assoc]
    exact min_le_min (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity))
  have b := cap p d
  unfold axisCharge traceDisplacement at b
  dsimp only at b
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at b
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (width_bounds _ _).1 wid 8)
    (by positivity : 0 ≤ traceNormalization g slope N ^ 2 * |sliceF μ (2*t+1)|)).trans
  rw [mul_pow,mul_assoc,show (2:ℝ)^8=256 by norm_num]
  exact mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 256)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.reflection_cancel
#print axioms Foundations.Substitutions.WilsonTick.face_scale_cap
