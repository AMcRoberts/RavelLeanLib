import Foundations.Substitutions.WilsonTick.RavelContactSplit

/-! # Exact transmission of a Wilson contact against a remote observable -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
open scoped Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] YM.Gauge.frobInner

namespace ContactSplit
variable {G : YM.Gauge} (S : ContactSplit G)
abbrev Index (S : ContactSplit G) := Sum (Fin S.n) (Fin S.m)

def action : S.Index → G.Mat
  | .inl i => G.colorMat (S.v i)
  | .inr j => G.mat (S.u j) - 1

def dual : S.Index → G.Mat
  | .inl i => G.colorMat (S.v i) * S.B
  | .inr j => (G.mat (S.u j) - 1) * S.H

def contact (i : S.Index) (P : G.El) :=
  inner ℝ (S.action i * G.mat P) (S.dual i)

def read (i : S.Index) (P : G.El) :=
  inner ℝ (G.mat P - 1) (S.dual i)

theorem price_contact (P : G.El) :
    (G.repDim : ℝ) * G.price P = ∑ i, (S.contact i 1 - S.contact i P) := by
  have trace : inner ℝ (G.mat P - 1) (1 : G.Mat) = -((G.repDim : ℝ) * G.price P) := by
    change ((G.mat P - 1)*star (1:G.Mat)).trace.re = -((G.repDim:ℝ) * (1 - _))
    rw [star_one,mul_one,Matrix.trace_sub,Complex.sub_re,Matrix.trace_one,Fintype.card_fin,
      Complex.natCast_re,mul_sub,mul_div_cancel₀ _ (by exact_mod_cast G.dimPos.ne' : (G.repDim:ℝ) ≠ 0)]
    ring
  rw [S.infinitesimal,S.finite] at trace
  have e (i : S.Index) : S.contact i 1 - S.contact i P =
      -inner ℝ (S.action i * (G.mat P - 1)) (S.dual i) := by
    rw [contact,contact,G.mat_one,mul_sub,inner_sub_left,neg_sub]
  simp_rw [e]
  rw [Finset.sum_neg_distrib,Fintype.sum_sum_type]
  exact (neg_eq_iff_eq_neg.mp trace.symm)

end ContactSplit

variable {g : GaugeGroup} {l : ℕ+}

theorem first_edit (hl : 2 ≤ l.val) (x : Site l) (d : Directions) (u : g.image)
    (U : Configuration g l) :
    plaquette (editLink (x,d.val.1) u U) x d.val.1 d.val.2 =
      u * plaquette U x d.val.1 d.val.2 := by
  have ne : x + Pi.single d.val.2 1 ≠ x := by
    have : Fact (1 < l.val) := ⟨hl⟩
    intro eq
    have e := congrFun (add_left_cancel (eq.trans (add_zero x).symm)) d.val.2
    simp at e
  simp [plaquette,editLink,ne,(ne_of_lt d.property).symm,mul_assoc]

variable (S : ContactSplit (gaugeCore g)) (x : Site l) (d : Directions)

def channelRate (i : S.Index) (U : Configuration g l) :=
  S.contact i (plaquette U x d.val.1 d.val.2)

def channelRead (i : S.Index) (U : Configuration g l) :=
  S.read i (plaquette U x d.val.1 d.val.2)

theorem channelRead_continuous (i : S.Index) : Continuous (channelRead S x d i) :=
  (((gaugeCore g).continuous_mat.comp (plaquette_continuous x d.val.1 d.val.2)).sub
    continuous_const).inner continuous_const

theorem channelRate_continuous (i : S.Index) : Continuous (channelRate S x d i) :=
  (((gaugeCore g).continuous_mat.comp (plaquette_continuous x d.val.1 d.val.2)).const_mul
    (S.action i)).inner continuous_const

theorem channel_derivative (hl : 2 ≤ l.val) (i : Fin S.n) :
    LinkDerivative (x,d.val.1) (S.v i) (channelRead S x d (.inl i))
      (channelRate S x d (.inl i)) := by
  refine ⟨channelRead_continuous _ _ _ _,channelRate_continuous _ _ _ _,?_⟩
  intro U t
  have h := (contact_matrix_derivative hl x d (S.v i)).along U t
  have a := (h.sub_const (1 : (gaugeCore g).Mat)).inner ℝ
    (hasDerivAt_const t (S.dual (.inl i)))
  rw [inner_zero_right,zero_add] at a
  exact a

theorem channel_finite (hl : 2 ≤ l.val) (j : Fin S.m) (U : Configuration g l) :
    channelRead S x d (.inr j) (editLink (x,d.val.1) (S.u j) U) -
      channelRead S x d (.inr j) U = channelRate S x d (.inr j) U := by
  unfold channelRead channelRate ContactSplit.read ContactSplit.contact
  erw [first_edit hl x d (S.u j) U,(gaugeCore g).mat_mul]
  rw [← inner_sub_left,sub_sub_sub_cancel_right]
  simp only [ContactSplit.action,sub_mul,one_mul]

def channelFactor (β : ℝ) : S.Index → Configuration g l → ℝ
  | .inl i => fun U => β * wilsonForce (x,d.val.1) (S.v i) U
  | .inr j => linkScore β (x,d.val.1) (S.u j)⁻¹

theorem channelFactor_continuous (β : ℝ) (i : S.Index) :
    Continuous (channelFactor S x d β i) := by
  cases i with
  | inl i => exact (wilsonForce_derivative (x,d.val.1) (S.v i)).rate.const_mul β
  | inr j => exact linkScore_continuous _ _ _

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

private theorem channel_int {μ : Measure (Configuration g l)} [IsFiniteMeasure μ]
    {f : Configuration g l → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem channel_transfer (hl : 2 ≤ l.val) (β : ℝ) (i : S.Index)
    {F : Configuration g l → ℝ} (hf : Continuous F)
    (away : ∀ u U, F (editLink (x,d.val.1) u U) = F U) :
    let μ := wilsonLaw g l β haar
    (∫ U, channelRate S x d i U * F U ∂μ) =
      ∫ U, channelFactor S x d β i U * channelRead S x d i U * F U ∂μ := by
  intro μ
  cases i with
  | inl i =>
    have h := wilson_ward haar β ((channel_derivative S x d hl i).mul
      (linkDerivative_away hf away))
    simp only [mul_zero,add_zero] at h
    simp only [channelFactor,mul_assoc]
    rw [integral_const_mul]
    exact h
  | inr j =>
    let Y := channelRead S x d (.inr j)
    let e := (x,d.val.1)
    let u : g.image := S.u j
    have hy : Continuous Y := channelRead_continuous _ _ _ _
    have h := linkScore_response haar β e u⁻¹ (show Continuous (fun U => Y U * F U) from hy.mul hf)
    rw [inv_inv] at h
    simp only [channelFactor,mul_assoc]
    apply Eq.trans _ h.symm
    have hi : Integrable (fun U => Y (editLink e u U) * F (editLink e u U)) μ :=
      channel_int ((hy.mul hf).comp (editLink_continuous e u))
    have hj : Integrable (fun U => Y U * F U) μ := channel_int (hy.mul hf)
    rw [← integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with U
    change channelRate S x d (.inr j) U * F U =
      Y (editLink (x,d.val.1) u U) * F (editLink (x,d.val.1) u U) - Y U * F U
    rw [away,← sub_mul]
    exact congrArg (· * F U) (channel_finite S x d hl j U).symm

/-- Use integration by parts only in the moving directions. Keeping the
finite contact in its original coordinates avoids an exponential likelihood
ratio in the observable. The all-channel identity remains channel_transfer. -/
def paidRate (β : ℝ) : S.Index → Configuration g l → ℝ
  | .inl i => fun U => channelFactor S x d β (.inl i) U * channelRead S x d (.inl i) U
  | .inr j => channelRate S x d (.inr j)

theorem paidRate_continuous (β : ℝ) (i : S.Index) : Continuous (paidRate S x d β i) := by
  cases i with
  | inl i => exact (channelFactor_continuous _ _ _ _ _).mul (channelRead_continuous _ _ _ _)
  | inr j => exact channelRate_continuous _ _ _ _

def transferredPrice (β : ℝ) (U : Configuration g l) :=
  (∑ i, (S.contact i 1 - paidRate S x d β i U)) /
    ((gaugeCore g).repDim : ℝ)

theorem transferredPrice_continuous (β : ℝ) :
    Continuous (transferredPrice S x d β) :=
  (continuous_finsetSum _ fun i _ => continuous_const.sub
    (paidRate_continuous S x d β i)).div_const _

theorem price_transfer (hl : 2 ≤ l.val) (β : ℝ) {F : Configuration g l → ℝ}
    (hf : Continuous F) (away : ∀ u U, F (editLink (x,d.val.1) u U) = F U) :
    let μ := wilsonLaw g l β haar
    (∫ U, plaqEnergy x d U * F U ∂μ) = ∫ U, transferredPrice S x d β U * F U ∂μ := by
  intro μ
  let D := ((gaugeCore g).repDim : ℝ)
  have hd : D ≠ 0 := Nat.cast_ne_zero.mpr (gaugeCore g).dimPos.ne'
  have eq (U : Configuration g l) :
      plaqEnergy x d U = (∑ i, (S.contact i 1 - channelRate S x d i U)) / D := by
    apply (eq_div_iff hd).mpr
    rw [mul_comm]
    exact S.price_contact _
  let a (i : S.Index) (U : Configuration g l) := S.contact i 1 * F U
  let b (i : S.Index) (U : Configuration g l) := channelRate S x d i U * F U
  let c (i : S.Index) (U : Configuration g l) :=
    paidRate S x d β i U * F U
  have ha (i) : Integrable (a i) μ := channel_int (hf.const_mul _)
  have hb (i) : Integrable (b i) μ := channel_int ((channelRate_continuous S x d i).mul hf)
  have hc (i) : Integrable (c i) μ := channel_int ((paidRate_continuous S x d β i).mul hf)
  simp only [eq,transferredPrice,div_mul_eq_mul_div,Finset.sum_mul,sub_mul,integral_div]
  congr 1
  change (∫ U, ∑ i, (a i U - b i U) ∂μ) = ∫ U, ∑ i, (a i U - c i U) ∂μ
  have ab (i) : Integrable (fun U => a i U - b i U) μ := (ha i).sub (hb i)
  have ac (i) : Integrable (fun U => a i U - c i U) μ := (ha i).sub (hc i)
  rw [integral_finsetSum _ fun i _ => ab i,integral_finsetSum _ fun i _ => ac i]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_sub (ha i) (hb i),integral_sub (ha i) (hc i)]
  cases i with
  | inl i => exact congrArg (_ - ·) (channel_transfer S x d haar hl β (.inl i) hf away)
  | inr j => rfl

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.price_transfer
