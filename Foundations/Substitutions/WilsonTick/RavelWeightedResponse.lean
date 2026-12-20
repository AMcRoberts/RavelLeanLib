import Foundations.Substitutions.WilsonTick.RavelSlabResponse

/-! # A variance inequality for spatially resolved Wilson sources -/

namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
noncomputable section

abbrev SlabWeight (l : ℕ+) := SpatialBase l → Directions → ℝ
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

private theorem weightedSlabRead_sub (w v : SlabWeight l) (μ : Measure (Configuration g l))
    [IsProbabilityMeasure μ] (t : ZMod l.val) (U : Configuration g l) :
    weightedSlabRead (w-v) μ t U = weightedSlabRead w μ t U - weightedSlabRead v μ t U := by
  have sub (t : ZMod l.val) (U : Configuration g l) :
      weightedSlabEnergy (w-v) t U = weightedSlabEnergy w t U - weightedSlabEnergy v t U := by
    simp only [weightedSlabEnergy, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hi (u : SlabWeight l) : Integrable (weightedSlabEnergy u 0) μ :=
    (weightedSlabEnergy_continuous u 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [weightedSlabRead,sub,integral_sub (hi w) (hi v)]
  ring

def slabPair (μ : Measure (Configuration g l)) (w v : SlabWeight l) (t s : ZMod l.val) :=
  ∫ U, weightedSlabRead w μ t U * weightedSlabRead v μ s U ∂μ

variable (haar : Measure g.image) [IsProbabilityMeasure haar] {β : ℝ}

theorem slabPair_shift (w v : SlabWeight l) (t s r : ZMod l.val) :
    let μ := wilsonLaw g l β haar
    slabPair μ w v (t+r) (s+r) = slabPair μ w v t s := by
  let μ := wilsonLaw g l β haar
  have eq := wilsonLaw_integral_shift (Pi.single timeAxis r) β haar
    (fun U => weightedSlabRead w μ t U * weightedSlabRead v μ s U)
  simp only [weightedSlabRead,weightedSlabEnergy_shift] at eq
  exact eq

variable [haar.IsHaarMeasure] (hl : l.val = 2*h) (hh : 2 ≤ h) (hβ : 0 ≤ β)

include hl hh in
theorem slabPair_exchange (w v : SlabWeight l) (t s : ZMod l.val) :
    let μ := wilsonLaw g l β haar
    slabPair μ w v t s = slabPair μ v w t s := by
  let μ := wilsonLaw g l β haar
  let f (U : Configuration g l) := weightedSlabRead w μ t U * weightedSlabRead v μ s U
  have hf : Continuous f := (weightedSlabRead_continuous w μ t).mul (weightedSlabRead_continuous v μ s)
  have e (U : Configuration g l) : f (reflConf U) =
      weightedSlabRead v μ (-1-s) U * weightedSlabRead w μ (-1-t) U := by
    unfold f
    rw [weightedSlabRead_refl hl hh,weightedSlabRead_refl hl hh,mul_comm]
  have shift := slabPair_shift (β := β) haar v w t s (-1-t-s)
  rw [show t+(-1-t-s) = -1-s by abel,show s+(-1-t-s) = -1-t by abel] at shift
  have mp : μ.map reflConf = μ := wilsonLaw_map_reflConf hl (by omega) haar
  calc
    _ = ∫ U, f U ∂μ.map reflConf := by rw [mp]; rfl
    _ = ∫ U, f (reflConf U) ∂μ := integral_map reflConf_continuous.measurable.aemeasurable
      hf.aestronglyMeasurable
    _ = slabPair μ v w (-1-s) (-1-t) := integral_congr_ae (Eventually.of_forall e)
    _ = _ := shift

include hl hh hβ in
theorem slabPair_le_diagonal (w v : SlabWeight l) (t s : ZMod l.val) :
    let μ := wilsonLaw g l β haar
    2 * slabPair μ w v t s ≤ slabPair μ w w t s + slabPair μ v v t s := by
  let μ := wilsonLaw g l β haar
  have hi (u z : SlabWeight l) :
      Integrable (fun U => weightedSlabRead u μ t U * weightedSlabRead z μ s U) μ :=
    ((weightedSlabRead_continuous u μ t).mul
      (weightedSlabRead_continuous z μ s)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have pos : 0 ≤ slabPair μ (w-v) (w-v) t s := by
    unfold slabPair
    rw [weightedSlabCorr_pair]
    exact weightedSlabCorr_nonneg haar hl hh _ hβ _
  have e : slabPair μ (w-v) (w-v) t s =
      (slabPair μ w w t s - slabPair μ w v t s) -
      (slabPair μ v w t s - slabPair μ v v t s) := by
    unfold slabPair
    simp only [weightedSlabRead_sub, sub_mul]
    simp only [mul_sub]
    have q := integral_sub ((hi w w).sub (hi w v)) ((hi v w).sub (hi v v))
    simp only [Pi.sub_apply] at q
    rw [q, integral_sub (hi w w) (hi w v), integral_sub (hi v w) (hi v v)]
  have sym : slabPair μ w v t s = slabPair μ v w t s := slabPair_exchange haar hl hh w v t s
  rw [e, ← sym] at pos
  dsimp only [μ] at *
  linarith


def slabVariance (μ : Measure (Configuration g l)) (w : ZMod l.val → SlabWeight l) :=
  ∫ U, (∑ t, weightedSlabRead (w t) μ t U)^2 ∂μ

theorem slabVariance_sum (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (w : ZMod l.val → SlabWeight l) :
    slabVariance μ w = ∑ t, ∑ s, slabPair μ (w t) (w s) t s := by
  have hi (t s) : Integrable (fun U =>
      weightedSlabRead (w t) μ t U * weightedSlabRead (w s) μ s U) μ :=
    ((weightedSlabRead_continuous (w t) μ t).mul
      (weightedSlabRead_continuous (w s) μ s)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  unfold slabVariance
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => hi t s]
  simp_rw [integral_finsetSum _ fun s _ => hi _ s]
  rfl

omit [haar.IsHaarMeasure] in
theorem slabVariance_const (w : SlabWeight l) :
    let μ := wilsonLaw g l β haar
    slabVariance μ (fun _ => w) = (l.val : ℝ) * ∑ t, weightedSlabCorr w μ t := by
  let μ := wilsonLaw g l β haar
  have row (t : ZMod l.val) : ∑ s, slabPair μ w w t s = ∑ s, weightedSlabCorr w μ s := by
    refine (Finset.sum_congr rfl (fun s _ => weightedSlabCorr_pair w (β := β) haar t s)).trans ?_
    exact Equiv.sum_comp (Equiv.subLeft t) (weightedSlabCorr w μ)
  dsimp only
  rw [slabVariance_sum]
  change (∑ t, ∑ s, slabPair μ w w t s) = _
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]

include hl hh hβ in
/-- Copy each time slice of the source through the full period. The mean
of the copied variances dominates the original variance for every real
source, with equality for a source constant in time. -/
theorem weightedSlab_copy_bound (w : ZMod l.val → SlabWeight l) :
    let μ := wilsonLaw g l β haar
    (l.val : ℝ) * slabVariance μ w ≤ ∑ t, slabVariance μ (fun _ => w t) := by
  let μ := wilsonLaw g l β haar
  let D (t : ZMod l.val) := ∑ s, weightedSlabCorr (w t) μ s
  have row (t) : ∑ s, slabPair μ (w t) (w t) t s = D t := by
    refine (Finset.sum_congr rfl fun s _ =>
      weightedSlabCorr_pair (w t) (β := β) haar t s).trans ?_
    exact Equiv.sum_comp (Equiv.subLeft t) (weightedSlabCorr (w t) μ)
  have col (s) : ∑ t, slabPair μ (w s) (w s) t s = D s := by
    refine (Finset.sum_congr rfl fun t _ =>
      weightedSlabCorr_pair (w s) (β := β) haar t s).trans ?_
    exact Equiv.sum_comp (Equiv.subRight s) (weightedSlabCorr (w s) μ)
  have hv : 2 * slabVariance μ w ≤ (∑ t, D t) + ∑ s, D s := by
    rw [slabVariance_sum,Finset.mul_sum]
    calc
      _ ≤ ∑ t, ∑ s, (slabPair μ (w t) (w t) t s + slabPair μ (w s) (w s) t s) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => slabPair_le_diagonal haar hl hh hβ (w t) (w s) t s
      _ = _ := by
        simp_rw [Finset.sum_add_distrib,row]
        exact congrArg ((∑ t, D t) + ·)
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => col s))
  have eq (t) : slabVariance μ (fun _ => w t) = (l.val : ℝ) * D t :=
    slabVariance_const haar (w t)
  change (l.val : ℝ) * slabVariance μ w ≤ ∑ t, slabVariance μ (fun _ => w t)
  simp_rw [eq]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.weightedSlab_copy_bound
