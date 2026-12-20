import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordPlane

/-! # Removing the exact Wilson vacuum before the spectral estimate -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}

variable {F G : Config g slope N p → ℝ}

theorem law_prob (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    IsProbabilityMeasure (law g slope N p) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  change IsProbabilityMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
  infer_instance

theorem plane_linear (cf : Continuous F) (cg : Continuous G) {H : Config g slope N p → ℝ}
    (ch : Continuous H) (hf : PlaneLocal g slope N p F)
    (hg : PlaneLocal g slope N p G) (hh : PlaneLocal g slope N p H) (a : ℝ) :
    plane g slope N p (fun U => F U + a * G U) H =
      plane g slope N p F H + a * plane g slope N p G H := by
  have := law_prob g slope N p
  have localFG : PlaneLocal g slope N p (fun U => F U + a * G U) :=
    fun U V e => by dsimp only; rw [hf U V e,hg U V e]
  rw [plane_eq (F := fun U => F U + a * G U) (cf.add (cg.const_mul a)) ch localFG hh,plane_eq cf ch hf hh,plane_eq cg ch hg hh]
  have A := (cf.mul (ch.comp reflConf_continuous)).integrable_of_hasCompactSupport
    (μ := law g slope N p) (HasCompactSupport.of_compactSpace _)
  have B := (cg.mul (ch.comp reflConf_continuous)).integrable_of_hasCompactSupport
    (μ := law g slope N p) (HasCompactSupport.of_compactSpace _)
  simp_rw [add_mul,mul_assoc]
  refine (integral_add A (B.const_mul a)).trans ?_
  rw [integral_const_mul]
  rfl

theorem plane_cs (cf : Continuous F) (cg : Continuous G)
    (hf : PlaneLocal g slope N p F) (hg : PlaneLocal g slope N p G) :
    plane g slope N p F G ^ 2 ≤ plane g slope N p F F * plane g slope N p G G := by
  have q (a : ℝ) : 0 ≤ plane g slope N p G G * (a*a) +
      (2 * plane g slope N p F G)*a + plane g slope N p F F := by
    let H := fun U => F U + a * G U
    have ch : Continuous H := cf.add (cg.const_mul a)
    have hh : PlaneLocal g slope N p H := fun U V e => by unfold H; rw [hf U V e,hg U V e]
    have pos := plane_nonneg H
    rw [show plane g slope N p H H = _ from plane_linear cf cg ch hf hg hh a,
      plane_symm F H,plane_symm G H,
      show plane g slope N p H F = _ from plane_linear cf cg cf hf hg hf a,
      show plane g slope N p H G = _ from plane_linear cf cg cg hf hg hg a,plane_symm G F] at pos
    linarith only [pos]
  have h := discrim_le_zero q
  unfold discrim at h
  linarith

def fluct (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (F : Config g slope N p → ℝ) :=
  fun U => F U + (-(∫ V, F V ∂law g slope N p)) * (1:ℝ)

theorem fluct_cont (cf : Continuous F) : Continuous (fluct g slope N p F) :=
  cf.add continuous_const

theorem PlaneLocal.fluctuate (hf : PlaneLocal g slope N p F) :
    PlaneLocal g slope N p (fluct g slope N p F) := by
  intro U V same
  unfold fluct
  rw [hf U V same]

theorem plane_vacuum (cf : Continuous F) (cg : Continuous G)
    (hf : PlaneLocal g slope N p F) (hg : PlaneLocal g slope N p G) :
    plane g slope N p (fluct g slope N p F) (fluct g slope N p G) =
      plane g slope N p F G - (∫ U, F U ∂law g slope N p)*(∫ U, G U ∂law g slope N p) := by
  have := law_prob g slope N p
  let I : Config g slope N p → ℝ := fun _ => 1
  have hi : PlaneLocal g slope N p I := fun _ _ _ => rfl
  have ci : Continuous I := continuous_const
  have sub (X : Config g slope N p → ℝ) (cx : Continuous X) (hx : PlaneLocal g slope N p X)
      (Y : Config g slope N p → ℝ) (cy : Continuous Y) (hy : PlaneLocal g slope N p Y) :
      plane g slope N p (fluct g slope N p X) Y =
        plane g slope N p X Y - (∫ U, X U ∂law g slope N p) * plane g slope N p Y I := by
    unfold fluct
    rw [plane_linear cx ci cy hx hi hy,plane_symm I Y,neg_mul,sub_eq_add_neg]
  have one : plane g slope N p I I = 1 := by
    rw [show plane g slope N p I I = _ from plane_one ci hi]
    simp [I]
  rw [sub F cf hf _ (fluct_cont cg) hg.fluctuate,plane_symm F,sub G cg hg F cf hf,
    sub G cg hg I ci hi,one,plane_symm G F,
    show plane g slope N p G I = _ from plane_one cg hg,
    show plane g slope N p F I = _ from plane_one cf hf]
  ring

end
end Foundations.Substitutions.WilsonTick.CloverNative
