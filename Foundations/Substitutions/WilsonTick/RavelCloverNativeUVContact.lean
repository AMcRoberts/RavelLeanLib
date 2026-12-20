import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPanelSpectrum

/-! # The diagonal projection pays for the unresolved clover cell -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


theorem clover_contact {l : ℕ+} {h : ℕ} {β : ℝ}
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]
    (hl : l.val = 2*h) (hh : 2 ≤ h) (x y : Site l) :
    let μ := wilsonLaw g l β haar
    |cloverPair μ x y| ≤ sliceF μ 0 := by
  intro μ
  have bound (f k : Configuration g l → ℝ) (cf : Continuous f) (ck : Continuous k) :
      2*|∫ U, f U*k U ∂μ| ≤ (∫ U, f U*f U ∂μ) + ∫ U, k U*k U ∂μ := by
    have i : Integrable (fun U => f U*f U) μ := wilsonRealInt (cf.mul cf)
    have j : Integrable (fun U => k U*k U) μ := wilsonRealInt (ck.mul ck)
    have u : Integrable (fun U => f U*k U) μ := wilsonRealInt (cf.mul ck)
    rw [← integral_add i j,
      ← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,
      ← integral_const_mul]
    apply abs_le.mpr
    have a := i.add j
    have b := u.const_mul (2:ℝ)
    constructor
    · rw [← integral_neg]
      exact integral_mono a.neg b (fun U => by dsimp; nlinarith [sq_nonneg (f U+k U)])
    exact integral_mono b a (fun U => by dsimp; nlinarith [sq_nonneg (f U-k U)])
  let C := fun z (U : Configuration g l) => cloverEnergy z U - sliceMean μ
  have cc (z) : Continuous (C z) := (clover_cont z).sub continuous_const
  have d (z : Site l) : cloverPair μ z z = cloverPair μ 0 0 := by
    simpa using clover_pair_shift (β := β) haar (0 : Site l) 0 z
  have e := bound (fun U => symE 0 U - sliceMean μ) (C 0)
    ((symE_continuous _).sub continuous_const) (cc 0)
  have w := axial_projection (β := β) haar hl hh 0 0 (by simp) (by simp)
  change (∫ U, (symE 0 U - sliceMean μ) * C 0 U ∂μ) = cloverPair μ 0 0 at w
  rw [w] at e
  change 2*|cloverPair μ 0 0| ≤ sliceTwo μ 0 0 + cloverPair μ 0 0 at e
  have b : 2*|cloverPair μ x y| ≤ cloverPair μ x x + cloverPair μ y y :=
    bound _ _ (cc x) (cc y)
  rw [d x,d y] at b
  simp only [sliceF,sliceCorr,Nat.cast_zero,Pi.single_zero]
  linarith only [e,b,le_abs_self (cloverPair μ 0 0)]

theorem contact_price (g : GaugeGroup) (hs : 0 < slope) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ p n,
      Real.log ((N:ℝ)+2)^2 * |raw g slope N p n| ≤ C := by
  obtain ⟨K,kp,cap⟩ := uniform_raw_bound g hs
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  refine ⟨4*K/slope^2,by positivity,?_⟩
  filter_upwards [cap] with N h p n
  have le : |raw g slope N p n| ≤ ravelTwoPoint g slope N p 0 :=
    clover_contact W.haar (ravel_lattice_even slope N p) (ravel_h_ge N p) 0 (tsite _ n)
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (sq_nonneg _))
    (sq_nonneg slope)).trans
  linarith only [h p 0]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
