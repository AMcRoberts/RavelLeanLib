import Foundations.Substitutions.WilsonTick.RavelCarrierPairing

/-! # Ordered and residual contributions on the same normalized fine law -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {l L : ℕ+} {s : ℝ} (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

omit [IsProbabilityMeasure haar] [haar.IsHaarMeasure] in
theorem fineTrace_cont (L : ℕ+) (t : ℕ → ℕ) (M : ℕ) :
    Continuous (fineTrace g L s haar t M) :=
  ((symE_continuous _).sub continuous_const).const_mul _

omit [haar.IsHaarMeasure] in
theorem fineTrace_zero (L : ℕ+) (t : ℕ → ℕ) (M : ℕ) :
    (∫ U, fineTrace g L s haar t M U ∂fineLaw haar L s M) = 0 := by
  let μ := fineLaw haar L s M
  let x := tsite (dyadicLen L M) (t M)
  have hi : Integrable (symE x) μ := wilsonRealInt (symE_continuous x)
  change (∫ U, dyadicZ g s M ^ 2 * (symE x U - sliceMean μ) ∂μ) = 0
  rw [integral_const_mul,integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [show (∫ U, symE x U ∂μ) = sliceMean μ from sliceMean_eq _ _,sub_self,mul_zero]

variable (S : ContactSplit (gaugeCore g))

def movingPrice (V : Configuration g l) :=
  plaqEnergy 0 baseFace V - orbitPrice S 0 baseFace V

theorem movingPrice_cont : Continuous (movingPrice (l := l) S) :=
  (plaqEnergy_continuous _ _).sub (orbitPrice_continuous S _ _)

section Algebra
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

theorem price_probe (V : Configuration g l) :
    linkProbe g l (1-S.Q) V = inner ℝ (1-S.Q) (1:(gaugeCore g).Mat) -
      ((gaugeCore g).repDim : ℝ) * movingPrice S V := by
  let G := gaugeCore g
  let P := plaquette V 0 0 1
  let d : ℝ := G.repDim
  have dp : d ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have e : inner ℝ (G.mat P - 1) (1:G.Mat) = -(d * G.price P) := by
    change ((G.mat P - 1)*star (1:G.Mat)).trace.re = -(d * (1 - (G.mat P).trace.re/d))
    rw [star_one,mul_one,Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Fintype.card_fin,
      Complex.natCast_re,mul_sub,mul_div_cancel₀ _ dp]
    unfold d
    ring
  have a : inner ℝ (G.mat P - 1) (1-S.Q) = -d * movingPrice S V := by
    rw [inner_sub_right,e]
    change -(d*G.price P) - S.finiteDefect P = -d*(G.price P - -S.finiteDefect P/d)
    field_simp
    ring
  rw [inner_sub_left,real_inner_comm (1-S.Q) (G.mat P),real_inner_comm (1-S.Q) (1:G.Mat)] at a
  change inner ℝ (1-S.Q) (G.mat P) = inner ℝ (1-S.Q) (1:G.Mat) - d * movingPrice S V
  linarith

theorem ordered_slow (hg : g.IsSimple) (hs : 0 < s)
    (len : ∀ j, 1 < (dyadicLen L j).val) (t : ℕ → ℕ) (m : ℕ) :
    Tendsto (fun M => ∫ U, fineTrace g L s haar t M U *
      movingPrice S (dyadicDown L m M U) ∂fineLaw haar L s M) atTop (𝓝 0) := by
  let d := ((gaugeCore g).repDim : ℝ)
  let c := inner ℝ (1-S.Q) (1:(gaugeCore g).Mat)
  let F := nativeFineRead haar hg hs L t
  have h := (moving_trace_slow hs len F m S).div_const (-d)
  rw [zero_div] at h
  refine h.congr fun M => ?_
  let μ := fineLaw haar L s M
  let H := fun U : Configuration g (dyadicLen L M) => movingPrice S (dyadicDown L m M U)
  let X := fineTrace g L s haar t M
  have cx : Continuous X := fineTrace_cont _ _ _ _
  have ch : Continuous H := (movingPrice_cont S).comp (dyadicDown_continuous _ _ _)
  have a : Integrable (fun U => c*X U) μ := (wilsonRealInt cx).const_mul _
  have b : Integrable (fun U => d*(X U*H U)) μ := (wilsonRealInt (cx.mul ch)).const_mul _
  have eq (U) : F.value M U * linkProbe g (dyadicLen L m) (1-S.Q) (dyadicDown L m M U) =
      c * X U - d * (X U * H U) := by
    rw [price_probe]
    change X U * (c - d * H U) = _
    ring
  have z : (∫ U, X U ∂μ) = 0 := fineTrace_zero _ _ _ _
  unfold finePair
  simp_rw [eq]
  rw [integral_sub a b,integral_const_mul,integral_const_mul,z,mul_zero,zero_sub]
  have dp : d ≠ 0 := Nat.cast_ne_zero.mpr (gaugeCore g).dimPos.ne'
  change -(d*(∫ U, X U*H U ∂μ))/(-d) = ∫ U, X U*H U ∂μ
  field_simp

end Algebra

def residualPair (L : ℕ+) (s : ℝ) (t : ℕ → ℕ) (m M : ℕ) :=
  ∫ U, fineTrace g L s haar t M U *
    (symE 0 U - sliceMean (fineLaw haar L s M) - movingPrice S (dyadicDown L m M U))
      ∂fineLaw haar L s M

theorem residual_exact (L : ℕ+) (s : ℝ) (t : ℕ → ℕ) (m M : ℕ) :
    residualPair haar S L s t m M =
      dyadicZ g s M^2 * sliceF (fineLaw haar L s M) (t M) -
      ∫ U, fineTrace g L s haar t M U * movingPrice S (dyadicDown L m M U) ∂fineLaw haar L s M := by
  let μ := fineLaw haar L s M
  let X := fineTrace g L s haar t M
  have cx : Continuous X := fineTrace_cont _ _ _ _
  have a : Integrable (fun U => X U * (symE 0 U - sliceMean μ)) μ :=
    wilsonRealInt (cx.mul ((symE_continuous _).sub continuous_const))
  have b : Integrable (fun U => X U * movingPrice S (dyadicDown L m M U)) μ :=
    wilsonRealInt (cx.mul ((movingPrice_cont _).comp (dyadicDown_continuous _ _ _)))
  unfold residualPair
  simp_rw [mul_sub _ (symE _ _ - _)]
  rw [integral_sub a b]
  congr 1
  rw [sliceF,sliceCorr,sliceTwo,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  unfold X fineTrace tsite
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.ordered_slow
#print axioms Foundations.Substitutions.WilsonTick.residual_exact
