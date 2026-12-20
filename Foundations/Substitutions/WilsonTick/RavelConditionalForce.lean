import Foundations.Substitutions.WilsonTick.RavelWilsonExcitation

/-! # Wilson force bound with an unchanged exterior weight -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

def rearFace (U : Configuration g l) (x : Site l) (i j : Axis) :=
  let y := x - Pi.single j 1
  U (x,i) * ((U (y+Pi.single i 1,j))⁻¹ * ((U (y,i))⁻¹ * U (y,j)))

theorem rear_eq (U : Configuration g l) (x : Site l) (i j : Axis) :
    let y := x - Pi.single j 1
    rearFace U x i j = (U (y,j))⁻¹ * (plaquette U y i j)⁻¹ * ((U (y,j))⁻¹)⁻¹ := by
  simp only [rearFace,plaquette,sub_add_cancel]
  group

theorem rear_color (U : Configuration g l) (x : Site l) (i j : Axis) :
    let y := x - Pi.single j 1
    (gaugeCore g).curvature (rearFace U x i j) =
      -(gaugeCore g).adjoint (U (y,j))⁻¹ (faceField U i j y) := by
  intro y
  rw [rear_eq]
  let G := gaugeCore g
  have h := G.curvature_conjugate (U (y,j))⁻¹ (plaquette U y i j)⁻¹
  erw [G.curvature_inv (plaquette U y i j),map_neg] at h
  exact h

theorem row_force (U : Configuration g l) (x : Site l) (i : Axis) :
    curvatureDivergence (x,i) U =
      ∑ j ∈ Finset.univ.erase i,
       (faceField U i j x + (gaugeCore g).curvature (rearFace U x i j)) := by
  rw [curvatureDivergence_eq,← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [faceField_self,map_zero,Pi.zero_apply,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [rear_color,← sub_eq_add_neg]
  rfl

theorem face_edit_pair (hl : 2 ≤ l.val) (x : Site l) {i j : Axis} (ne : j ≠ i)
    (v : g.image) (U : Configuration g l) :
    plaquette (editLink (x,i) v U) x i j = v * plaquette U x i j ∧
    rearFace (editLink (x,i) v U) x i j = v * rearFace U x i j := by
  have : Fact (1 < l.val) := ⟨hl⟩
  have nz : (Pi.single j 1 : Site l) ≠ 0 := by
    intro e
    have a := congrFun e j
    simp at a
  have a : x + Pi.single j 1 ≠ x := by simp [nz]
  have b : x - Pi.single j 1 ≠ x := by simp [nz]
  simp [plaquette,rearFace,editLink,a,b,ne,mul_assoc]

def contactRate (G : YM.Gauge) (v : G.Color) (P : G.El) :=
  -(G.colorMat v * (G.colorMat v * G.mat P)).trace.re / (G.repDim:ℝ)

section
attribute [local instance] YM.Gauge.frobInner

theorem rate_upper (G : YM.Gauge) (v : G.Color) (P : G.El) :
    contactRate G v P ≤ ‖v‖^2 := by
  let X := G.colorMat v
  have e : inner ℝ (X*G.mat P) X = (G.repDim:ℝ) * contactRate G v P := by
    change (X * G.mat P * star X).trace.re = (G.repDim:ℝ) *
      (-(X * (X * G.mat P)).trace.re / (G.repDim:ℝ))
    rw [show star X = -X from G.colorMat_skew v,mul_neg,Matrix.trace_neg,Complex.neg_re,
      Matrix.trace_mul_comm (X * G.mat P),mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr G.dimPos.ne')]
  have a := real_inner_le_norm (X * G.mat P) X
  rw [e,YM.Gauge.frob_mul_eq _ _ (G.mat_mul_star P),← sq,
    show ‖X‖ = G.colorScale * ‖v‖ from G.colorMat_norm v,mul_pow,G.colorScale_sq] at a
  exact le_of_mul_le_mul_left a (Nat.cast_pos.mpr G.dimPos)
end

theorem moving_face_derivative (e : Site l × Axis) (v : WilsonColor g)
    (P : Configuration g l → g.image) (hc : Continuous P)
    (act : ∀ u U, P (editLink e u U) = u * P U) :
    LinkDerivative e v (fun U => inner ℝ v ((gaugeCore g).curvature (P U)))
      (fun U => contactRate (gaugeCore g) v (P U)) := by
  let G := gaugeCore g
  let T : G.Mat →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin G.repDim) ℝ ℂ).toContinuousLinearMap
  have hm : Continuous (fun U => G.mat (P U)) := G.continuous_mat.comp hc
  refine ⟨continuous_const.inner (G.continuous_curvature.comp hc),
    (T.continuous.comp ((hm.const_mul (G.colorMat v)).const_mul (G.colorMat v))).neg.div_const _,?_⟩
  intro U t
  have eq (s : ℝ) : G.mat (P (linkFlow e v s U)) =
      NormedSpace.exp (s • G.colorMat v) * G.mat (P U) := by
    exact (congrArg G.mat (act (G.lieExp (s • v)) U)).trans
      ((G.mat_mul _ _).trans (by rw [G.mat_lieExp,map_smul]))
  have hp : HasDerivAt (fun s => G.mat (P (linkFlow e v s U)))
      (G.colorMat v * G.mat (P (linkFlow e v t U))) t := by
    simp_rw [eq,← mul_assoc]
    exact (hasDerivAt_exp_smul_const' (G.colorMat v) t).mul_const _
  have dh := T.hasFDerivAt.comp_hasDerivAt t (hp.const_mul (G.colorMat v))
  have val (s : ℝ) : inner ℝ v (G.curvature (P (linkFlow e v s U))) =
      -(G.colorMat v * G.mat (P (linkFlow e v s U))).trace.re / (G.repDim:ℝ) :=
    (curvature_trace G v _).symm
  erw [funext val]
  exact dh.neg.div_const _

private theorem derivative_add {e : Site l × Axis} {v : WilsonColor g}
    {f a k b : Configuration g l → ℝ} (h : LinkDerivative e v f a)
    (h' : LinkDerivative e v k b) : LinkDerivative e v (f+k) (a+b) :=
  ⟨h.value.add h'.value,h.rate.add h'.rate,fun U t => (h.along U t).add (h'.along U t)⟩

private theorem derivative_sum {e : Site l × Axis} {v : WilsonColor g}
    {f a : Axis → Configuration g l → ℝ} (S : Finset Axis)
    (h : ∀ j ∈ S, LinkDerivative e v (f j) (a j)) :
    LinkDerivative e v (∑ j ∈ S, f j) (∑ j ∈ S, a j) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const,continuous_const,fun _ _ => hasDerivAt_const _ _⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact derivative_add (h _ (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem force_derivative_bound (hl : 2 ≤ l.val) (x : Site l) (i : Axis) (v : WilsonColor g) :
    ∃ D, LinkDerivative (x,i) v (wilsonForce (x,i) v) D ∧ ∀ U, D U ≤ 6 * ‖v‖^2 := by
  let G := gaugeCore g
  let S := Finset.univ.erase i
  let f (j : Axis) (U : Configuration g l) := inner ℝ v (faceField U i j x)
  let b (j : Axis) (U : Configuration g l) := inner ℝ v (G.curvature (rearFace U x i j))
  let a (j : Axis) (U : Configuration g l) := contactRate G v (plaquette U x i j)
  let c (j : Axis) (U : Configuration g l) := contactRate G v (rearFace U x i j)
  have eq : wilsonForce (x,i) v = ∑ j ∈ S, (f j + b j) := by
    funext U
    rw [wilsonForce_color,row_force,inner_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => inner_add_right _ _ _
  refine ⟨∑ j ∈ S, (a j + c j),?_,?_⟩
  · rw [eq]
    refine derivative_sum S fun j hj => ?_
    have ne := (Finset.mem_erase.mp hj).1
    have hr : Continuous (fun U : Configuration g l => rearFace U x i j) := by
      unfold rearFace
      exact (continuous_apply _).mul ((continuous_apply _).inv.mul
        ((continuous_apply _).inv.mul (continuous_apply _)))
    exact derivative_add
      (moving_face_derivative (x,i) v _ (plaquette_continuous _ _ _)
        (fun u U => (face_edit_pair hl x ne u U).1))
      (moving_face_derivative (x,i) v _ hr (fun u U => (face_edit_pair hl x ne u U).2))
  · intro U
    rw [Finset.sum_apply]
    apply (Finset.sum_le_sum (fun j _ => show (a j + c j) U ≤ ‖v‖^2 + ‖v‖^2 from
      add_le_add (rate_upper G v _) (rate_upper G v _))).trans_eq
    have card : S.card = 3 := by
      rw [show S = Finset.univ.erase i from rfl,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,show Fintype.card Axis = 4 from Fintype.card_fin _]
    rw [Finset.sum_const,card,nsmul_eq_mul]
    push_cast
    ring

theorem wilsonRealInt {μ : Measure (Configuration g l)} [IsFiniteMeasure μ]
    {f : Configuration g l → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem force_sq_continuous (x : Site l) (i : Axis) :
    Continuous (fun U : Configuration g l => ‖curvatureDivergence (x,i) U‖^2) := by
  let b := EuclideanSpace.basisFun (gaugeCore g).ColorIndex ℝ
  have eq (U : Configuration g l) : ‖curvatureDivergence (x,i) U‖^2 =
      ∑ k, wilsonForce (x,i) (b k) U ^ 2 := by
    simp_rw [wilsonForce_color]
    exact (b.sum_sq_inner_right _).symm
  simp_rw [eq]
  exact continuous_finsetSum _ fun k _ => (wilsonForce_derivative _ (b k)).rate.pow 2

/-- Conditional second moment on the interacting measure, with all six
oriented faces retained. The weight may see every other link. -/
theorem weighted_force (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (hl : 2 ≤ l.val) (β : ℝ) (x : Site l) (i : Axis)
    {F : Configuration g l → ℝ} (cf : Continuous F) (nn : ∀ U, 0 ≤ F U)
    (fix : ∀ u U, F (editLink (x,i) u U) = F U) :
    let μ := wilsonLaw g l β haar
    β * (∫ U, ‖curvatureDivergence (x,i) U‖^2 * F U ∂μ) ≤
      6 * (Fintype.card (gaugeCore g).ColorIndex : ℝ) * ∫ U, F U ∂μ := by
  intro μ
  let b := EuclideanSpace.basisFun (gaugeCore g).ColorIndex ℝ
  have per (v : WilsonColor g) (hv : ‖v‖ = 1) :
      β * (∫ U, wilsonForce (x,i) v U ^ 2 * F U ∂μ) ≤ 6 * ∫ U, F U ∂μ := by
    obtain ⟨D,hd,cost⟩ := force_derivative_bound hl x i v
    have h := wilson_ward haar β (hd.mul (linkDerivative_away cf fix))
    simp only [mul_zero,add_zero,← mul_assoc,← sq] at h
    rw [← h,← integral_const_mul]
    apply integral_mono (wilsonRealInt (hd.rate.mul cf)) (wilsonRealInt (cf.const_mul _))
    intro U
    exact mul_le_mul_of_nonneg_right (by simpa [hv] using cost U) (nn U)
  have eq (U : Configuration g l) : ‖curvatureDivergence (x,i) U‖^2 =
      ∑ k, wilsonForce (x,i) (b k) U ^ 2 := by
    simp_rw [wilsonForce_color]
    exact (b.sum_sq_inner_right _).symm
  have hi (k) : Integrable (fun U => wilsonForce (x,i) (b k) U ^ 2 * F U) μ :=
    wilsonRealInt (((wilsonForce_derivative _ (b k)).rate.pow 2).mul cf)
  simp_rw [eq,Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => hi k,Finset.mul_sum]
  apply (Finset.sum_le_sum (fun k _ => per (b k) (b.orthonormal.1 k))).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.weighted_force
