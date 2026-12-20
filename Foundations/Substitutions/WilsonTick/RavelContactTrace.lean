import Foundations.Substitutions.WilsonTick.RavelFiniteContact
import Foundations.Substitutions.WilsonTick.RavelRecoveryTrace

/-! # Exact divergence and finite orbit representation of the Wilson trace pair -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} (S : ContactSplit (gaugeCore g))

def channelConstant :=
  (∑ i : Fin S.n, S.contact (.inl i) 1) / ((gaugeCore g).repDim : ℝ)

def divergencePrice (x : Site l) (d : Directions) (U : Configuration g l) :=
  (∑ i : Fin S.n, inner ℝ (S.v i) (curvatureDivergence (x,d.val.1) U) *
    channelRead S x d (.inl i) U) / ((gaugeCore g).repDim : ℝ)

theorem price_channels (x : Site l) (d : Directions) (β : ℝ) (U : Configuration g l) :
    transferredPrice S x d β U =
      channelConstant S - β * divergencePrice S x d U +
        residualPrice S (plaquette U x d.val.1 d.val.2) := by
  let P := plaquette U x d.val.1 d.val.2
  have b : (∑ i : Fin S.m, (S.contact (.inr i) 1 - paidRate S x d β (.inr i) U)) =
      -S.finiteDefect P := by
    erw [S.finiteDefect_channels P,← Finset.sum_neg_distrib]
    simp only [neg_sub,paidRate,channelRate,P]
  rw [transferredPrice,Fintype.sum_sum_type,b,add_div]
  congr 1
  simp only [paidRate,channelFactor,wilsonForce_color,channelConstant,divergencePrice,
    Finset.sum_sub_distrib,← mul_div_assoc,Finset.mul_sum,mul_assoc,sub_div]

def divergenceCell (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, divergencePrice S (x+cellOffset d b) d U) / 16

def finiteCell (x : Site l) (U : Configuration g l) :=
  ∑ d : Directions, (∑ b : Corner, residualPrice S
    (plaquette U (x+cellOffset d b) d.val.1 d.val.2)) / 16

def traceChannels (β : ℝ) (x : Site l) (U : Configuration g l) :=
  finiteCell S x U - β * divergenceCell S x U

theorem responseCell_channels (x : Site l) (β : ℝ) (U : Configuration g l) :
    responseCell S β x U = 6 * channelConstant S + traceChannels S β x U := by
  simp only [responseCell,price_channels,traceChannels,finiteCell,divergenceCell,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,add_div,sub_div,
    mul_div_assoc,← Finset.mul_sum]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card Directions = 6 by decide,nsmul_eq_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    show Fintype.card Axis = 4 from Fintype.card_fin _,nsmul_eq_mul]
  push_cast
  ring

theorem traceChannels_continuous (x : Site l) (β : ℝ) :
    Continuous (traceChannels S β x) := by
  have eq : traceChannels S β x = fun U => responseCell S β x U - 6*channelConstant S := by
    funext U
    rw [responseCell_channels,add_sub_cancel_left]
  rw [eq]
  exact (responseCell_continuous S β x).sub continuous_const

def fluctuation (μ : Measure (Configuration g l)) (F : Configuration g l → ℝ)
    (U : Configuration g l) := F U - ∫ V, F V ∂μ

theorem centered_channels (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x : Site l) (β : ℝ) :
    centeredResponse S β μ x = fluctuation μ (traceChannels S β x) := by
  funext U
  unfold centeredResponse fluctuation
  simp_rw [responseCell_channels]
  rw [integral_add (integrable_const _) ((traceChannels_continuous S x β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),integral_const,probReal_univ,one_smul,add_sub_add_left_eq_sub]

def channelPair (μ : Measure (Configuration g l)) (β : ℝ) (x y : Site l) :=
  ∫ U, fluctuation μ (traceChannels S β x) U * fluctuation μ (traceChannels S β y) U ∂μ

/-- No large-volume approximation, running-coupling limit, or near-flatness
hypothesis enters this identity. -/
theorem trace_channels_exact (C : WilsonFamily g) (Z : ℕ → ℝ) (N p n : ℕ)
    (hn : 3 ≤ n) (hl : n+2 < (C.period p * C.denominator N).val) :
    let L := C.period p * C.denominator N
    let μ := wilsonLaw g L (C.beta N p) C.haar
    cellMomentProfile C Z N p n =
      Z N^2 * channelPair S μ (C.beta N p) (tsite L n) 0 := by
  have : IsProbabilityMeasure C.haar := C.probability
  have : C.haar.IsHaarMeasure := C.invariantHaar
  intro L μ
  have e : cellMomentProfile C Z N p n = Z N^2 * cellPair μ (tsite L n) 0 :=
    congrArg Complex.re (cellMoment_pair C Z N p (tsite L n) 0)
  rw [e,pair_transfer S (C.beta N p) C.haar (by omega) (axial_apart hn hl)]
  simp only [centered_channels,channelPair,μ,L]

theorem connected_channels [PreconnectedSpace g.image] (β : ℝ)
    (x : Site l) (U : Configuration g l) :
    traceChannels S β x U = -β * divergenceCell S x U := by
  have h (P : g.image) : residualPrice S P = 0 := by
    unfold residualPrice
    erw [connected_defect_zero S P,neg_zero,zero_div]
  simp only [traceChannels,finiteCell,h,Finset.sum_const_zero,zero_div,zero_sub,neg_mul]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.trace_channels_exact
#print axioms Foundations.Substitutions.WilsonTick.connected_channels
