import Foundations.Substitutions.WilsonTick.RavelCloverNativePopulation
import Foundations.Substitutions.WilsonTick.RavelCloverNativeScale

/-! # The extra scalar insertion in the original Wilson family
The old observable labels keep their old values. All new labels use the
same finite stencil, with amplitude specified before taking limits.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def factor (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  scale g slope N p / traceNormalization g slope N

def family (g : GaugeGroup) (slope : ℝ) : WilsonFamily g :=
  let W := cloverFamily g slope
  { W with
    Token := W.Token ⊕ ℂ
    insertion := fun N p v x U => match v with
      | .inl a => W.insertion N p a x U
      | .inr c => (factor g slope N p : ℂ) * W.insertion N p (.inr c) x U }

theorem regular (g : GaugeGroup) (hs : 0 < slope) :
    WilsonRegularity (family g slope) where
  running := (clover_regular g hs).running
  continuous N p v x := by
    cases v with
    | inl a => exact (clover_regular g hs).continuous N p a x
    | inr c => exact ((clover_regular g hs).continuous N p (.inr c) x).const_mul _
  invariant N p v x t U := by
    cases v with
    | inl a => exact (clover_regular g hs).invariant N p a x t U
    | inr c =>
      exact congrArg ((factor g slope N p : ℂ) * ·)
        ((clover_regular g hs).invariant N p (.inr c) x t U)
  localSupport v := by
    cases v with
    | inl a => exact (clover_regular g hs).localSupport a
    | inr c =>
      obtain ⟨S,h⟩ := (clover_regular g hs).localSupport (.inr c)
      exact ⟨S,fun N p x U V e => congrArg ((factor g slope N p : ℂ) * ·) (h N p x U V e)⟩


def axial (g : GaugeGroup) (slope c : ℝ) (N p n : ℕ) :=
  ((family g slope).finiteMoment N p (labels c)
    ![tsite (ravelLattice g slope N p) n,0]).re

theorem weighted_moment (g : GaugeGroup) (slope c : ℝ) (N p : ℕ)
    (x : Fin 2 → Site (ravelLattice g slope N p)) :
    (family g slope).finiteMoment N p (labels c) x =
      ((c * factor g slope N p)^2 : ℂ) * (cloverFamily g slope).finiteMoment N p cloverLabels x := by
  unfold WilsonFamily.finiteMoment
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  simp only [Fin.prod_univ_two,family,labels,cloverFamily,cloverLabels]
  ring

open CloverSplit in
theorem factor_at (g : GaugeGroup) (s : ℝ) (hs : 0 ≤ s) (N p : ℕ) :
    CloverNative.factor g s N p * traceNormalization g s N = CloverNative.scale g s N p := by
  unfold CloverNative.factor
  by_cases nonzero : traceNormalization g s N ≠ 0
  · exact div_mul_cancel₀ _ nonzero
  have vanish := not_not.mp nonzero
  have lower : traceEnvelope g s N ≤ 0 := by
    rw [traceNormalization,inv_eq_zero,Real.sqrt_eq_zero'] at vanish
    exact vanish
  let W := ravelWilsonFamily g s
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have finite : BddAbove (traceLevels g s N) := by
    refine ⟨zoomWeight traceRadius * 24^2,?_⟩
    rintro _ ⟨q,r,pos,fit,_,rfl⟩
    have raw : ravelTwoPoint g s N q (2*oddScale r N + 1) ≤ 24^2 := by
      let μ := wilsonLaw g (ravelLattice g s N q) (W.beta N q) W.haar
      exact (le_abs_self _).trans (uniform_slice_abs μ 0 (tsite _ (2*oddScale r N+1)))
    exact (mul_le_mul_of_nonneg_left raw (zoomWeight_pos pos (fit.trans_lt radius_lt)).le).trans
      (mul_le_mul_of_nonneg_right (zoomWeight_mono pos fit (le_refl _)) (sq_nonneg _))
  have localZero : CloverNative.envelope g s N p ≤ 0 := by
    apply le_of_not_gt
    intro posEnv
    obtain ⟨r,pos,fit,one,hit⟩ := UVCells.below (UVCells.nonempty posEnv) posEnv
    have lim := address_fit (N := N) pos fit
    have room : oddScale r N + 2 ≤ (p+1)*(N+2) := by
      unfold oddAddress at lim
      have total : N+2 ≤ (p+1)*(N+2) := le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos _)
      exact le_trans (by omega : oddScale r N + 2 ≤ N+2) total
    have nn := CloverSplit.corr_nonneg false W.haar (ravel_lattice_even (g := g) s N p)
      (ravel_h_ge N p) (ravel_beta_nonneg (g := g) hs N p) one room
    simp only [CloverSplit.part,Bool.false_eq_true,if_false] at nn
    have le : CloverNative.raw g s N p (oddAddress N r) ≤
        ravelTwoPoint g s N p (oddAddress N r) := sub_nonneg.mp nn
    exact hit.not_ge ((mul_le_mul_of_nonneg_left le (zoomWeight_pos pos (fit.trans_lt radius_lt)).le).trans
      ((le_csSup finite (show _ ∈ traceLevels g s N from ⟨p,r,pos,fit,one,rfl⟩)).trans lower))
  have scaleZero : CloverNative.scale g s N p = 0 := by
    rw [CloverNative.scale,Real.sqrt_eq_zero_of_nonpos localZero,inv_zero]
  rw [scaleZero,zero_div,zero_mul]

/-- Direct axial identity even on unresolved and zero-scale grids. -/
theorem axial_at (g : GaugeGroup) (s : ℝ) (hs : 0 ≤ s) (N p k : ℕ) (c : ℝ) :
    axial g s c N p k = c^2 * read g s N p k := by
  let x : Fin 2 → Site (ravelLattice g s N p) := ![tsite _ k,0]
  have pair := (CloverNative.weighted_moment g s c N p x).trans
    (congrArg (_ * ·) (clover_moment (g := g) (slope := s) (N := N) (p := p) x))
  refine (congrArg Complex.re pair).trans ?_
  unfold x
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,← Complex.ofReal_mul,← Complex.ofReal_pow,
    Complex.ofReal_re,cloverRead,CloverNative.read,CloverNative.raw,cloverF]
  rw [← mul_assoc,← mul_pow,mul_assoc c,factor_at g s hs,mul_pow,mul_assoc]

theorem axial_eq (_hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N in atTop, ∀ (p n : ℕ) (c : ℝ), axial g slope c N p n = c^2 * read g slope N p n := by
  exact Eventually.of_forall fun N p k c => axial_at g slope hs.le N p k c

def target (g : GaugeGroup) := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4

theorem calibrated (hg : g.IsSimple) (hs : 0 < slope) {A : ℝ} (hA : 0 < A) :
    ∃ c > 0, ∀ᶠ N in atTop, ∀ p n, A * axial g slope c N p n = target g * read g slope N p n := by
  have hp : 0 < target g := Wick.amplitude_positive hg
  refine ⟨Real.sqrt (target g / A),by positivity,?_⟩
  filter_upwards [axial_eq hg hs] with N h p n
  rw [h,Real.sq_sqrt (by positivity)]
  field_simp

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.calibrated
