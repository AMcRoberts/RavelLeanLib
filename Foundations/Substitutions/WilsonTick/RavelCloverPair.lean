import Foundations.Substitutions.WilsonTick.RavelCornerBound

/-! # A scalar plaquette insertion centered in every direction

The average keeps each face once in the total action and its expectation
equals the original slice mean. The cross terms are all retained.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} {β : ℝ}

def cloverEnergy (x : Site l) (U : Configuration g l) :=
  (∑ b : AxisBits, cornerAction x b U)/16

theorem clover_cont (x : Site l) : Continuous (cloverEnergy (g := g) x) :=
  (continuous_finsetSum _ fun _ _ => cornerAction_cont _ _).div_const _

theorem clover_as_slices (x : Site l) (U : Configuration g l) :
    cloverEnergy x U = (∑ b : AxisBits, signedSlice b x U)/16 := by
  let e : Equiv.Perm AxisBits := (turnBit_invol timeAxis).toPerm
  have a : (∑ b, cornerAction x (turnBit timeAxis b) U) = ∑ b, cornerAction x b U :=
    Equiv.sum_comp e (fun b => cornerAction x b U)
  unfold cloverEnergy signedSlice
  rw [← Finset.sum_div,Finset.sum_add_distrib,a]
  ring

theorem clover_total (U : Configuration g l) : ∑ x, cloverEnergy x U = wilsonEnergy U := by
  have each (b : AxisBits) : ∑ x, cornerAction x b U = wilsonEnergy U := by
    rw [wilsonEnergy_eq_sum,Fintype.sum_prod_type]
    unfold cornerAction
    rw [Finset.sum_comm,Finset.sum_comm (f := fun x d => plaqEnergy x d U)]
    refine Finset.sum_congr rfl fun d _ => ?_
    let z : Site l := cornerBase 0 d b
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
    change plaqEnergy _ d U = plaqEnergy (x+z) d U
    congr 1
    funext i
    simp [z,cornerBase,sub_eq_add_neg]
  unfold cloverEnergy
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [each]
  simp [show Fintype.card AxisBits = 16 by decide]

theorem clover_shift (x z : Site l) (U : Configuration g l) :
    cloverEnergy x (shiftConf z U) = cloverEnergy (x+z) U := by
  simp only [cloverEnergy,cornerAction_shift]

theorem clover_permute (σ : Equiv.Perm Axis) (x : Site l) (U : Configuration g l) :
    cloverEnergy x (permuteConf σ U) = cloverEnergy (permuteSite σ x) U := by
  unfold cloverEnergy
  exact congrArg (· / 16) (Fintype.sum_equiv (permuteBits σ) _ _
    fun b => cornerAction_permute σ x b U)

def cloverPair (μ : Measure (Configuration g l)) (x y : Site l) :=
  ∫ U, (cloverEnergy x U - sliceMean μ) * (cloverEnergy y U - sliceMean μ) ∂μ

theorem clover_comm (μ : Measure (Configuration g l)) (x y : Site l) :
    cloverPair μ x y = cloverPair μ y x := by unfold cloverPair; simp_rw [mul_comm]

theorem clover_expand (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ] (x y : Site l) :
    256 * cloverPair μ x y = ∑ b : AxisBits, ∑ c : AxisBits, signedPair μ b c x y := by
  let X := fun b z (U : Configuration g l) => signedSlice b z U - sliceMean μ
  have e (z : Site l) (U : Configuration g l) :
      ∑ b, X b z U = 16 * (cloverEnergy z U - sliceMean μ) := by
    rw [clover_as_slices]
    unfold X
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      show Fintype.card AxisBits = 16 by decide,nsmul_eq_mul]
    push_cast
    ring
  have a (b c) : Integrable (fun U => X b x U * X c y U) μ :=
    (((signedSlice_cont _ _).sub continuous_const).mul
      ((signedSlice_cont _ _).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 256 * cloverPair μ x y = ∑ b, ∑ c, ∫ U, X b x U * X c y U ∂μ
  simp_rw [← integral_finsetSum _ fun c _ => a _ c]
  rw [← integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => a b c),
    cloverPair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp_rw [← Finset.mul_sum,← Finset.sum_mul,e]
  ring

variable (haar : Measure g.image) [IsProbabilityMeasure haar]

theorem clover_pair_shift (x y z : Site l) :
    cloverPair (wilsonLaw g l β haar) (x+z) (y+z) =
      cloverPair (wilsonLaw g l β haar) x y := by
  let μ := wilsonLaw g l β haar
  have e := wilsonLaw_integral_shift z β haar
    (fun U => (cloverEnergy x U - sliceMean μ) * (cloverEnergy y U - sliceMean μ))
  simp only [clover_shift] at e
  exact e

theorem clover_pair_permute (σ : Equiv.Perm Axis) (x y : Site l) :
    cloverPair (wilsonLaw g l β haar) x y =
      cloverPair (wilsonLaw g l β haar) (permuteSite σ x) (permuteSite σ y) := by
  let μ := wilsonLaw g l β haar
  have e := wilsonLaw_integral_permute σ β haar
    (fun U => (cloverEnergy x U - sliceMean μ) * (cloverEnergy y U - sliceMean μ))
  simp only [clover_permute] at e
  exact e.symm

variable [haar.IsHaarMeasure]

theorem clover_mean (hl : l.val = 2*h) (hh : 2 ≤ h) (x : Site l) :
    let μ := wilsonLaw g l β haar
    ∫ U, cloverEnergy x U ∂μ = sliceMean μ := by
  intro μ
  have a (b) : (∫ U, signedSlice b x U ∂μ) = sliceMean μ := by
    have e := wilsonLaw_integral_shift x β haar (signedSlice b (0 : Site l))
    have z := axial_orbit (β := β) hl hh haar (0 : Site l) 0
      (by simp) (by simp) (fun r _ => r) b
    simp only [signedSlice_shift,zero_add] at e
    exact e.trans z
  simp_rw [clover_as_slices]
  rw [integral_div,integral_finsetSum _ fun b _ =>
    (signedSlice_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [a]
  simp [show Fintype.card AxisBits = 16 by decide]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_expand
#print axioms Foundations.Substitutions.WilsonTick.clover_total
#print axioms Foundations.Substitutions.WilsonTick.clover_mean
