import Foundations.Substitutions.WilsonTick.RavelBoundaryPeak
import Foundations.Substitutions.WilsonTick.RavelLatticeReflection

/-! # Strict Wilson reflection from a positive fiber of the crossing links -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}
  (hl : l.val = 2*h) (hh : 2 ≤ h)

include hl hh in
theorem strict_reflection {β : ℝ} (hb : 0 < β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (F : (PosLink (l := l) h → g.image) → ℝ) (hf : Continuous F)
    (inv : ∀ W X, F (gam W X) = F X)
    (z : PosLink (l := l) h → g.image) (pos : ∀ X, feat X = feat z → 0 < F X) :
    0 < ∫ U, F (posPart U) * F (mirPart U) ∂wilsonLaw g l β haar := by
  let ν := Measure.pi fun _ : PosLink (l := l) h => haar
  let f (X : PosLink (l := l) h → g.image) := F X * Real.exp (-(β * posEnergy X))
  have cf : Continuous f := hf.mul (Real.continuous_exp.comp
    (posEnergy_continuous.const_mul _).neg)
  obtain ⟨m,hm⟩ := positive_feature_degree (μ := ν) (v := feat)
    feat_continuous cf z (fun X he => mul_pos (pos X he) (Real.exp_pos _))
  let A := fun X => (F X : ℂ)
  have eq : boundaryFeatureRead haar β A = fun X => (f X : ℂ) := by
    funext X
    simp [boundaryFeatureRead,A,inv,f]
  have hpow : 0 < boundaryPower haar β A m := by
    rw [boundaryPower,eq]
    exact hm
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hf).continuousOn
  have a := wilson_reflection_floor hl hh hb.le haar A (Complex.continuous_ofReal.comp hf).measurable
    ((norm_nonneg _).trans (hB z trivial)) (fun X => hB X trivial) m
  have hp := wilsonPartition_pos l β haar
  have ha := lt_of_lt_of_le (by positivity) a
  simpa only [A,Complex.conj_ofReal,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_re] using ha

include hl hh in
theorem feat_plane {X Y : PosLink (l := l) h → g.image} (he : feat X = feat Y)
    (x : Site l) (hx : siteTime x = 0) (i : Axis) (hi : i ≠ timeAxis) :
    recon X 1 1 (x,i) = recon Y 1 1 (x,i) := by
  have hl2 : 2 ≤ l.val := by omega
  let d : Directions := ⟨(i,timeAxis),by
    change i < timeAxis
    exact (by decide : ∀ j : Axis, j ≠ timeAxis → j < timeAxis) i hi⟩
  let p := (x - Pi.single timeAxis 1,d)
  have ht : siteTime p.1 + 1 = 2*h := by
    unfold p
    simp only [siteTime_sub_time x hl2,hx,zero_add,Nat.mod_eq_of_lt (by omega : l.val-1 < l.val)]
    omega
  have hp : plaqCross h p := ⟨rfl,Or.inr ht⟩
  have be : bLink (h := h) p = (x,i) := by
    rw [bLink,if_neg (by omega : siteTime p.1 + 1 ≠ h)]
    simp [p,d]
  have lp : linkPos h (x,i) := Or.inl ⟨hi,by simp [hx]; omega⟩
  rw [recon_pos lp,recon_pos lp]
  apply (gaugeCore g).mat_injective
  ext a b
  apply Complex.ext
  · have e := congrFun he (p,(a,b),true)
    simp only [feat,if_pos hp,be,if_true] at e
    exact e
  · have e := congrFun he (p,(a,b),false)
    simp only [feat,if_pos hp,be,Bool.false_eq_true,if_false] at e
    exact e

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.strict_reflection
