import Foundations.Substitutions.Dynamics.RootArithmetic
import Foundations.Substitutions.Dynamics.SadicTheoremsAB
import Foundations.Substitutions.Dynamics.PisotResolution
import Foundations.Substitutions.Dynamics.OverlapCoincidence

/-!
# Pisot, Irreducibility, and Degree-One Products for S-adic Compatible Families

This module proves that for every finite word `w : List F.ι` (`0 < w.length`) over a
compatible substitution family `F : CompatibleSubstFamily d`:
1. `(F.mat ^ w.length).charpoly` is a Pisot polynomial with Pisot root `F.beta ^ w.length`
   (`isPisotPoly_mat_pow`);
2. `((F.mat ^ w.length).map (Int.castRingHom ℚ)).charpoly` is irreducible over `ℚ`
   (`irreducible_mat_pow`);
3. The periodic product substitution `directiveSubst F w hw` has `|det| = 1`, `LengthVec`,
   pure discrete spectrum (`PisotSpec.Resolution.tiling_pure_point`), and exponential
   unmatched-overlap decay (`PisotSpec.OverlapCoincidence.unmatched_decay`);
4. `ctx.DegreeOneProducts` is equivalently `∀ w hw, ∃ z, (ctx.perSRT w hw).degree z = 1`
   (`degreeOneProducts_iff_exists_degree_one`).
-/

namespace PisotSpec.SadicCommonMatrix

open Matrix Polynomial PisotSpec PisotSpec.Subst
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.PhysicalWordRealization CompactOriginalPhysicalSource

noncomputable section

private lemma isRoot_charpoly_of_pisot {d : ℕ} {M : Matrix (Fin d) (Fin d) ℤ} {β : ℝ}
    (hP : IsPisotPoly M.charpoly β) :
    (M.charpoly.map (Int.castRingHom ℂ)).IsRoot (β : ℂ) := by
  have hne : (M.charpoly.map (Int.castRingHom ℂ)) ≠ 0 := (hP.1.map _).ne_zero
  exact (Polynomial.rootMultiplicity_pos hne).mp (by rw [hP.2.2.1]; exact zero_lt_one)

private lemma mulVec_pow_eigenvector {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (v : Fin d → ℂ) (μ : ℂ) (hv : A *ᵥ v = μ • v) :
    ∀ L : ℕ, (A ^ L) *ᵥ v = (μ ^ L) • v := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

/-- For any `0 < L`, `(F.mat ^ L).charpoly` is a Pisot polynomial with Pisot root `F.beta ^ L`. -/
theorem isPisotPoly_mat_pow {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    {L : ℕ} (hL : 0 < L) :
    IsPisotPoly (F.mat ^ L).charpoly (F.beta ^ L) := by
  exact PisotSpec.RootArithmetic.isPisotPoly_pow_of_pisot F.mat F.pisot hL

/-- For any `0 < L`, `((F.mat ^ L).map (Int.castRingHom ℚ)).charpoly` is irreducible over `ℚ`. -/
theorem irreducible_mat_pow {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    {L : ℕ} (hL : 0 < L) :
    Irreducible (((F.mat ^ L).map (Int.castRingHom ℚ)).charpoly) := by
  have hdet : (F.mat ^ L).det ≠ 0 := by
    rw [Matrix.det_pow]
    exact pow_ne_zero L (abs_pos.mp (by rw [F.unimodular]; exact one_pos))
  have hc0 : (F.mat ^ L).charpoly.coeff 0 ≠ 0 := by
    intro h
    exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, h, mul_zero])
  rw [Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (Matrix.charpoly_monic _).isPrimitive).mp
      (irreducible_of_pisot (isPisotPoly_mat_pow F hL) hc0)

/-- The single substitution `σ_w : Subst d` associated to a nonempty word `w : List F.ι`. -/
def directiveSubst {d : ℕ} (F : CompatibleSubstFamily d) (w : List F.ι) (_hw : 0 < w.length) :
    Subst d where
  img a := directiveWord F w a

lemma directiveSubst_mat {d : ℕ} (F : CompatibleSubstFamily d) (w : List F.ι) (hw : 0 < w.length) :
    (directiveSubst F w hw).mat = F.mat ^ w.length := by
  ext a b
  show (((directiveWord F w b).count a : ℤ)) = (F.mat ^ w.length) a b
  have hab : ab (directiveWord F w b) a = ((F.mat ^ w.length) *ᵥ Pi.single b 1) a :=
    congrFun (directive_word_ab F w b) a
  simpa [ab, Matrix.mulVec_single, mul_one] using hab

lemma directiveSubst_det_ne_zero {d : ℕ} (F : CompatibleSubstFamily d) (w : List F.ι)
    (hw : 0 < w.length) :
    (directiveSubst F w hw).mat.det ≠ 0 := by
  rw [directiveSubst_mat, Matrix.det_pow]
  exact pow_ne_zero _ (abs_pos.mp (by rw [F.unimodular]; exact one_pos))

lemma directiveSubst_pisot {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    (w : List F.ι) (hw : 0 < w.length) :
    IsPisotPoly (directiveSubst F w hw).mat.charpoly (F.beta ^ w.length) := by
  rw [directiveSubst_mat]
  exact isPisotPoly_mat_pow F hw

lemma directiveSubst_irreducible {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    (w : List F.ι) (hw : 0 < w.length) :
    Irreducible (((directiveSubst F w hw).mat.map (Int.castRingHom ℚ)).charpoly) := by
  rw [directiveSubst_mat]
  exact irreducible_mat_pow F hw

lemma directiveSubst_lengths {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    (w : List F.ι) (hw : 0 < w.length) :
    (directiveSubst F w hw).LengthVec (F.beta ^ w.length) F.ell := by
  obtain ⟨s₀⟩ := F.nonemptyι
  have hlen0 := F.lengths s₀
  refine ⟨hlen0.1, fun b => ?_⟩
  have heigen : ∀ k : ℕ, ∑ a : Fin d, F.ell a * ((F.mat ^ k) a b : ℝ) = F.ell b * F.beta ^ k := by
    intro k
    induction k generalizing b with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ']
      calc ∑ a : Fin d, F.ell a * (((F.mat * F.mat ^ k) a b : ℤ) : ℝ)
          = ∑ a : Fin d, F.ell a * ∑ c : Fin d, (F.mat a c : ℝ) * ((F.mat ^ k) c b : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Matrix.mul_apply]
        _ = ∑ c : Fin d, (∑ a : Fin d, F.ell a * (F.mat a c : ℝ)) * ((F.mat ^ k) c b : ℝ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ c : Fin d, (F.ell c * F.beta) * ((F.mat ^ k) c b : ℝ) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have hc := hlen0.2 c
            rw [F.same_mat s₀] at hc
            rw [hc]
        _ = (∑ c : Fin d, F.ell c * ((F.mat ^ k) c b : ℝ)) * F.beta := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
        _ = (F.ell b * F.beta ^ k) * F.beta := by rw [ih b]
        _ = F.ell b * F.beta ^ (k + 1) := by rw [pow_succ]; ring
  rw [directiveSubst_mat]
  exact (heigen w.length).symm

/-- Every periodic product `directiveSubst F w hw` has pure discrete spectrum on its
physical tiling flow (`PisotSpec.Resolution.tiling_pure_point`). -/
theorem directiveSubst_pure_point {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    (w : List F.ι) (hw : 0 < w.length) :
    ∀ (a : Fin d),
      (∃ (μ : MeasureTheory.Measure (PhysicalTiling (directiveSubst F w hw).img F.ell)),
        MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ t : ℝ, MeasureTheory.MeasurePreserving
          ((physicalFlow (directiveSubst F w hw).img F.ell).act t) μ μ) ∧
      ∀ (μ : MeasureTheory.Measure (PhysicalTiling (directiveSubst F w hw).img F.ell))
        [MeasureTheory.IsProbabilityMeasure μ]
        (preserving : ∀ t : ℝ, MeasureTheory.MeasurePreserving
          ((physicalFlow (directiveSubst F w hw).img F.ell).act t) μ μ),
        PureDiscreteSpectra (flowProfile (physicalFlow (directiveSubst F w hw).img F.ell) μ preserving) :=
  fun a =>
    have spectrum := PisotSpec.Resolution.tiling_pure_point
      ((directiveSubst F w hw).invertiblePisot_isPrimitive
        ⟨directiveSubst_det_ne_zero F w hw,_,directiveSubst_pisot F w hw⟩)
      (directiveSubst_lengths F w hw)
      (OverlapCoincidence.realized_finite (directiveSubst_pisot F w hw) (directiveSubst_lengths F w hw))
      (PisotSpec.SplitSlow.no_real_trap_of_det_ne_zero (directiveSubst_pisot F w hw) (directiveSubst_lengths F w hw)
        (directiveSubst_det_ne_zero F w hw))
    ⟨spectrum.1.mp ((SpectralBridge.PisotSpectrum.tiling_nonempty_iff (directiveSubst_lengths F w hw) a).mpr
      (directiveSubst_pisot F w hw).2.1), spectrum.2⟩

/-- Every periodic product `directiveSubst F w hw` satisfies exponential unmatched-overlap decay
(`PisotSpec.OverlapCoincidence.unmatched_decay`). -/
theorem directiveSubst_unmatched_decay {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)
    (w : List F.ι) (hw : 0 < w.length) :
    ∃ K : ℕ, ∃ θ : ℝ, 0 < K ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ (o : Overlap d), (directiveSubst F w hw).RealOverlap (F.beta ^ w.length) F.ell o →
        ∀ k : ℕ,
          OverlapCoincidence.unmatchedWidth (directiveSubst F w hw) (F.beta ^ w.length) F.ell (k * K) o ≤
            θ ^ k * ((F.beta ^ w.length) ^ (k * K) * ovLen F.ell o) :=
  OverlapCoincidence.unmatched_decay (zero_lt_one.trans (directiveSubst_pisot F w hw).2.1)
    (directiveSubst_lengths F w hw)
    (OverlapCoincidence.realized_finite (directiveSubst_pisot F w hw) (directiveSubst_lengths F w hw))
    (PisotSpec.SplitSlow.no_real_trap_of_det_ne_zero (directiveSubst_pisot F w hw) (directiveSubst_lengths F w hw)
      (directiveSubst_det_ne_zero F w hw))

/-- `DegreeOneProducts` holds if and only if for every nonempty word `w`, the self-replicating
tiling `ctx.perSRT w hw` has at least one point of covering degree 1. -/
theorem degreeOneProducts_iff_exists_degree_one {d : ℕ} [NeZero d]
    {F : CompatibleSubstFamily d} (ctx : SadicGeomContext d F) :
    ctx.DegreeOneProducts ↔ ∀ (w : List F.ι) (hw : 0 < w.length),
      ∃ z : ctx.Hsub, (ctx.perSRT w hw).degree z = 1 := by
  constructor
  · intro hdeg w hw
    exact ((ctx.perSRT w hw).genericDegree_eq_one_iff).mp (hdeg w hw)
  · intro hex w hw
    exact ((ctx.perSRT w hw).genericDegree_eq_one_iff).mpr (hex w hw)

end

end PisotSpec.SadicCommonMatrix
