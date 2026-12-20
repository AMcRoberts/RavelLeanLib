import Foundations.Substitutions.WilsonTick.RavelCloverPair

/-! # Every spatial strip is paid by the original axial envelope -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {l : ℕ+} {N p : ℕ}

theorem clover_range (x : Site l) (U : Configuration g l) :
    0 ≤ cloverEnergy x U ∧ cloverEnergy x U ≤ 24 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      plaqEnergy_nonneg _ _ _) (by norm_num)
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
  apply le_trans (b := ∑ _ : AxisBits, ∑ _ : Directions, (2:ℝ))
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => plaqEnergy_le_two _ _ _
  · norm_num [show Fintype.card Directions = 6 by decide,show Fintype.card AxisBits = 16 by decide]

theorem clover_abs (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x y : Site l) : |cloverPair μ x y| ≤ 24^2 := by
  have mean : sliceMean μ ≤ 24 := by
    have q := integral_mono (μ := μ)
      ((symE_continuous 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (24:ℝ)) (symE_bounded _)
    simpa [sliceMean] using q
  have mn : 0 ≤ sliceMean μ := integral_nonneg fun U => symE_nonnegative _ _
  have b (z : Site l) (U : Configuration g l) : |cloverEnergy z U - sliceMean μ| ≤ 24 :=
    abs_le.mpr ⟨by linarith [(clover_range z U).1],by linarith [(clover_range z U).2]⟩
  have e (U : Configuration g l) :
      ‖(cloverEnergy x U - sliceMean μ) * (cloverEnergy y U - sliceMean μ)‖ ≤ 24^2 := by
    rw [Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (b x U) (b y U) (abs_nonneg _) (by norm_num)
  simpa [cloverPair,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ)
    (Eventually.of_forall e)


def cloverRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x y : Site (ravelLattice g slope N p)) :=
  let W := ravelWilsonFamily g slope
  traceNormalization g slope N ^ 2 *
    cloverPair (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar) x y

theorem clover_half (hs : 0 ≤ slope) {k : ℕ} (hk : 1 ≤ k)
    (d : Site (ravelLattice g slope N p)) (lo : 2*k+1 ≤ siteTime d)
    (hi : siteTime d ≤ (p+1)*(N+2)) :
    |cloverRead g slope N p d 0| ≤
      traceNormalization g slope N ^ 2 * ravelTwoPoint g slope N p (2*k+1) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar
  let Z := traceNormalization g slope
  let B := Z N ^ 2 * ravelTwoPoint g slope N p (2*k+1)
  have e : 256 * cloverRead g slope N p d 0 =
      ∑ b : AxisBits, ∑ c : AxisBits, Z N ^ 2 * signedPair μ b c d 0 := by
    change 256 * (Z N ^ 2 * cloverPair μ d 0) = _
    rw [mul_left_comm,clover_expand,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<256)
  rw [← abs_of_pos (by norm_num : (0:ℝ)<256),← abs_mul,e,abs_of_pos (by norm_num : (0:ℝ)<256)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ : AxisBits, ∑ _ : AxisBits, B)
  · exact Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun c _ => signed_half_strip_le hs Z N p b c hk d lo hi)
  · apply le_of_eq
    change _ = 256*B
    simp [show Fintype.card AxisBits = 16 by decide]
    ring

theorem clover_rotate (x y : Site (ravelLattice g slope N p)) (i : Axis) :
    ∃ d : Site (ravelLattice g slope N p),
      siteTime d = axisTicks (x-y) i ∧ cloverRead g slope N p x y = cloverRead g slope N p d 0 := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let L := ravelLattice g slope N p
  let μ := wilsonLaw g L (W.beta N p) W.haar
  let σ := Equiv.swap timeAxis i
  let u := permuteSite σ (x-y)
  have q : cloverPair μ x y = cloverPair μ u 0 := by
    have z := clover_pair_shift (β := W.beta N p) W.haar (x-y) 0 y
    rw [sub_add_cancel,zero_add] at z
    exact z.trans (clover_pair_permute (β := W.beta N p) W.haar σ (x-y) 0)
  have a : siteTime u = ((x-y) i).val := by
    change ((x-y) (σ.symm timeAxis)).val = _
    simp [σ]
  by_cases e : siteTime u ≤ L.val - siteTime u
  · exact ⟨u,by unfold axisTicks; rw [← a,min_eq_left e],congrArg (_ * ·) q⟩
  · have ne : NeZero (u timeAxis) := ⟨by
      intro f
      have z : siteTime u = 0 := by rw [siteTime,f,ZMod.val_zero]
      omega⟩
    have z : siteTime (-u) = L.val-siteTime u := by
      simp only [siteTime,Pi.neg_apply,ZMod.val_neg_of_ne_zero,L]
    have eq : cloverPair μ u 0 = cloverPair μ (-u) 0 := by
      rw [clover_comm μ u 0]
      simpa using clover_pair_shift (β := W.beta N p) W.haar (-u) 0 u
    refine ⟨-u,?_,congrArg (_ * ·) (q.trans eq)⟩
    unfold axisTicks
    rw [← a,min_eq_right (le_of_not_ge e),z]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clover_half
#print axioms Foundations.Substitutions.WilsonTick.clover_rotate
