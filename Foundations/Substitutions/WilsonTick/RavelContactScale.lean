import Foundations.Substitutions.WilsonTick.RavelContactTrace

/-! # Nonzero local normalization of the divergence response -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} (S : ContactSplit (gaugeCore g))

section Algebra
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

theorem channelConstant_eq :
    channelConstant S = ‖1 - S.Q‖^2 / ((gaugeCore g).repDim : ℝ) := by
  let G := gaugeCore g
  have h := S.infinitesimal (1-S.Q)
  simp only [mul_sub,S.fixed,sub_zero] at h
  rw [channelConstant,← real_inner_self_eq_norm_sq,inner_sub_right]
  simp only [ContactSplit.contact,ContactSplit.action,ContactSplit.dual,YM.Gauge.mat_one]
  rw [h,add_sub_cancel_right]

theorem channelConstant_positive (hg : g.IsSimple) : 0 < channelConstant S := by
  let G := gaugeCore g
  have ne : (1:G.Mat) ≠ S.Q := by
    intro he
    have h (X : G.Mat) (hx : X ∈ G.lie) : X = 0 := by
      let v := G.colorIso.symm ⟨X,hx⟩
      have eq : G.colorMat v = X := congrArg Subtype.val (G.colorIso.apply_symm_apply ⟨X,hx⟩)
      have z := S.fixed v
      rw [← he,mul_one] at z
      exact eq.symm.trans z
    obtain ⟨X,hx,Y,_,hn⟩ := (gaugeCore_simple hg).1
    exact hn (by rw [h X hx,zero_mul,mul_zero,sub_self])
  rw [channelConstant_eq]
  exact div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) _)
    (Nat.cast_pos.mpr G.dimPos)
end Algebra

theorem divergencePrice_continuous (x : Site l) (d : Directions) :
    Continuous (divergencePrice S x d) := by
  unfold divergencePrice
  simp_rw [← wilsonForce_color]
  exact (continuous_finsetSum _ fun i _ =>
    ((wilsonForce_derivative (x,d.val.1) (S.v i)).rate.mul
      (channelRead_continuous S x d (.inl i)))).div_const _

theorem divergence_scale (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val:ℝ) → ∀ (x : Site l) (d : Directions),
        let μ := wilsonLaw g l β haar
        let loss := channelConstant S - β * ∫ U, divergencePrice S x d U ∂μ
        0 ≤ loss ∧ β * loss ≤ K := by
  obtain ⟨D,_,h⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨2*Real.exp D,by positivity,fun l m hl hm β hb hL x d => ?_⟩
  let μ := wilsonLaw g l β haar
  let R (U : Configuration g l) := residualPrice S (plaquette U x d.val.1 d.val.2)
  have hi {f : Configuration g l → ℝ} (hc : Continuous f) : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Integrable R μ := hi
    (((S.finiteDefect_continuous.comp (plaquette_continuous x d.val.1 d.val.2)).neg).div_const _)
  have ha : Integrable (plaqEnergy (g := g) x d) μ := hi (plaqEnergy_continuous _ _)
  have hj : Integrable (fun U => β * divergencePrice S x d U) μ :=
    (hi (divergencePrice_continuous S x d)).const_mul _
  have eq : (∫ U, plaqEnergy x d U ∂μ) =
      channelConstant S - β * (∫ U, divergencePrice S x d U ∂μ) + ∫ U, R U ∂μ := by
    have e := price_transfer S x d haar (by omega) β (F := fun _ => 1)
      continuous_const (fun _ _ => rfl)
    simp only [mul_one,price_channels] at e
    apply e.trans
    have hk : Integrable (fun U => channelConstant S - β * divergencePrice S x d U) μ :=
      (integrable_const _).sub hj
    rw [integral_add hk hr,integral_sub (integrable_const _) hj,integral_const_mul,
      integral_const,probReal_univ,one_smul]
  have lo : 0 ≤ ∫ U, R U ∂μ := integral_nonneg fun U => (residualPrice_bounds S _).1
  have up : (∫ U, R U ∂μ) ≤ ∫ U, plaqEnergy x d U ∂μ :=
    integral_mono hr ha fun U => (residualPrice_bounds S _).2
  have est := h l m hl hm β hb hL x d 1
  rw [Nat.factorial_one,Nat.cast_one,one_mul] at est
  simp only [pow_one,integral_const_mul] at est
  change β / 2 * (∫ U, plaqEnergy x d U ∂μ) ≤ Real.exp D at est
  dsimp only
  constructor
  · linarith
  · nlinarith [congrArg (β * ·) eq]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.channelConstant_positive
#print axioms Foundations.Substitutions.WilsonTick.divergence_scale
