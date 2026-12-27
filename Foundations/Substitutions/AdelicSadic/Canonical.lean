/- Ravel Project, various models
Dan Rust and Claude, common-matrix S-adic manuscript. Generalized
from the project proof for nonsingular incidence matrices. -/
import Foundations.Substitutions.AdelicSadic.Prefixes
import Foundations.Substitutions.Dynamics.PisotResolution
import Foundations.Substitutions.Dynamics.LatticeNoTrap
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Zero
namespace PisotSpec.AdelicSadic

open Matrix PisotSpec PisotSpec.Subst PisotSpec.OrderedResidueSupport
open MeasureTheory ENNReal
open scoped BigOperators ENNReal

noncomputable section

/-- Geometric and dynamical data for a compatible substitution family `F`,
collecting the Perron eigenvectors `u`, `v`, the contracting norm `normH` on `H`,
and the primitivity index `n₀`. All fields are standard properties of any
`Family`. -/
structure SadicGeomContext (d : ℕ) [NeZero d] (F : Family d) where
  u : Fin d → ℝ
  positive : ∀ i, 0 < u i
  v : Fin d → ℝ
  hv_pos : ∀ i : Fin d, 0 < v i
  hv_left : ∀ j : Fin d, (∑ i : Fin d, v i * (F.mat i j : ℝ)) = F.beta * v j
  hu_right : ∀ i : Fin d, (∑ j : Fin d, (F.mat i j : ℝ) * u j) = F.beta * u i
  hβ : 1 < F.beta
  huv : psiR v u ≠ 0
  normH : (Fin d → ℝ) → ℝ
  hnorm_cont : Continuous normH
  hnorm_zero : normH 0 = 0
  hnorm_nonneg : ∀ x, 0 ≤ normH x
  hnorm_neg : ∀ x, normH (-x) = normH x
  hnorm_eq_zero : ∀ x, normH x = 0 → x = 0
  hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x
  hnorm_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH x ≤ C₂ * ‖x‖
  hnorm_add : ∀ x y, normH (x + y) ≤ normH x + normH y
  nu : ℝ
  c₁ : ℝ
  hnu0 : 0 ≤ nu
  hnu1 : nu < 1
  hc₁ : 0 ≤ c₁
  hcomm : ∀ x : Fin d → ℤ,
    proj u v (fun i => ((F.mat *ᵥ x) i : ℝ)) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj u v (fun k => (x k : ℝ)) j
  hcontr : ∀ z : Fin d → ℝ, proj u v z = z →
    normH (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * z j) ≤ nu * normH z
  hproper : ∀ (s : F.ι) (b : Fin d) (t : List (Fin d)),
    t <+: (F.subst s).iter 1 b → t ≠ (F.subst s).iter 1 b →
    normH (proj u v (fun i => (ab t i : ℝ))) ≤ c₁
  n₀ : ℕ
  hprim : ∀ (σ' : ℕ → F.ι) (m : ℕ), n₀ ≤ m → ∀ j k : Fin d, j ∈ segWord F σ' 0 m k

namespace SadicGeomContext

variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)

lemma hβ_pos (ctx : SadicGeomContext d F) : 0 < F.beta :=
  lt_trans zero_lt_one ctx.hβ

lemma proj_mulVec (y : Fin d → ℝ) :
    proj ctx.u ctx.v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj ctx.u ctx.v y j := by
  have hpsi : psiR ctx.v (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) =
      F.beta * psiR ctx.v y := by
    simp only [psiR, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ i : Fin d, ctx.v i * ((F.mat i j : ℝ) * y j)
        = (∑ i : Fin d, ctx.v i * (F.mat i j : ℝ)) * y j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = F.beta * ctx.v j * y j := by rw [ctx.hv_left j]
      _ = F.beta * (ctx.v j * y j) := by ring
  ext i
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpsi]
  have hsum : ∑ j : Fin d, (F.mat i j : ℝ) * (y j - psiR ctx.v y / psiR ctx.v ctx.u * ctx.u j) =
      (∑ j : Fin d, (F.mat i j : ℝ) * y j) -
        (psiR ctx.v y / psiR ctx.v ctx.u) * (∑ j : Fin d, (F.mat i j : ℝ) * ctx.u j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, ctx.hu_right i]
  have hβ0 : F.beta ≠ 0 := ctx.hβ_pos.ne'
  field_simp

end SadicGeomContext
end

namespace Canonical

variable {d : ℕ} [NeZero d] (F : Family d)

/-! ### Perron vectors -/

omit [NeZero d] in
lemma mat_nonneg (i j : Fin d) : 0 ≤ F.mat i j := by
  obtain ⟨s₀⟩ := F.nonemptyι
  rw [← F.same_mat s₀]
  exact Nat.cast_nonneg _

/-- The transposed substitution: `σᵀ(b)` contains `M_{b a}` copies of `a`. -/
def transSubst : Subst d where
  img b := PisotSpec.LatticeNoTrap.countWord (fun a => (F.mat b a).toNat)

lemma transSubst_mat : (transSubst F).mat = F.matᵀ := by
  ext a b
  show (((PisotSpec.LatticeNoTrap.countWord (fun a => (F.mat b a).toNat)).count a : ℕ) : ℤ) = F.mat b a
  have h := congrFun (PisotSpec.LatticeNoTrap.ab_countWord (fun a => (F.mat b a).toNat)) a
  simp only [ab] at h
  rw [h]
  exact Int.toNat_of_nonneg (mat_nonneg F b a)

lemma exists_u : ∃ u : Fin d → ℝ, (∀ i, 0 < u i) ∧
    ∀ i, (∑ j : Fin d, (F.mat i j : ℝ) * u j) = F.beta * u i := by
  have hdet : (transSubst F).mat.det ≠ 0 := by
    rw [transSubst_mat, Matrix.det_transpose]
    exact F.nonsingular
  have hp : IsPisotPoly (transSubst F).mat.charpoly F.beta := by
    rw [transSubst_mat, Matrix.charpoly_transpose]; exact F.pisot
  obtain ⟨ℓ, hpos, heq⟩ := PisotSpec.Resolution.exists_lengthVec hdet hp
  refine ⟨ℓ, hpos, fun i => ?_⟩
  have := heq i
  rw [transSubst_mat] at this
  simp only [Matrix.transpose_apply] at this
  rw [mul_comm (F.beta), this]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The right Perron vector. -/
noncomputable def u : Fin d → ℝ := (exists_u F).choose

lemma u_pos (i : Fin d) : 0 < u F i := (exists_u F).choose_spec.1 i

lemma hu_right (i : Fin d) : (∑ j : Fin d, (F.mat i j : ℝ) * u F j) = F.beta * u F i :=
  (exists_u F).choose_spec.2 i

omit [NeZero d] in
lemma ell_pos (i : Fin d) : 0 < F.ell i := by
  obtain ⟨s₀⟩ := F.nonemptyι; exact (F.lengths s₀).1 i

omit [NeZero d] in
lemma hv_left (j : Fin d) : (∑ i : Fin d, F.ell i * (F.mat i j : ℝ)) = F.beta * F.ell j := by
  obtain ⟨s₀⟩ := F.nonemptyι
  have h := (F.lengths s₀).2 j
  rw [F.same_mat s₀] at h
  rw [← h]; ring

lemma psi_uv_pos : 0 < psiR F.ell (u F) :=
  Finset.sum_pos (fun i _ => mul_pos (ell_pos F i) (u_pos F i)) Finset.univ_nonempty

lemma huv : psiR F.ell (u F) ≠ 0 := (psi_uv_pos F).ne'

lemma psiR_mulVec (y : Fin d → ℝ) :
    psiR F.ell (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) = F.beta * psiR F.ell y := by
  simp only [psiR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i : Fin d, F.ell i * ((F.mat i j : ℝ) * y j)
      = (∑ i : Fin d, F.ell i * (F.mat i j : ℝ)) * y j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = F.beta * (F.ell j * y j) := by rw [hv_left F j]; ring

lemma proj_mulVec_real (y : Fin d → ℝ) :
    proj (u F) F.ell (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * y j) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj (u F) F.ell y j := by
  ext i
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR_mulVec F]
  have hsum : ∑ j : Fin d, (F.mat i j : ℝ) * (y j - psiR F.ell y / psiR F.ell (u F) * u F j) =
      (∑ j : Fin d, (F.mat i j : ℝ) * y j) -
        (psiR F.ell y / psiR F.ell (u F)) * (∑ j : Fin d, (F.mat i j : ℝ) * u F j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, hu_right F i]
  have hβ0 : F.beta ≠ 0 := (lt_trans zero_lt_one F.pisot.2.1).ne'
  have := huv F
  field_simp

lemma hcomm (x : Fin d → ℤ) :
    proj (u F) F.ell (fun i => ((F.mat *ᵥ x) i : ℝ)) =
      fun i => ∑ j : Fin d, (F.mat i j : ℝ) * proj (u F) F.ell (fun k => (x k : ℝ)) j := by
  rw [← proj_mulVec_real F]
  congr 1
  ext i; simp [Matrix.mulVec, dotProduct]

/-! ### The spectral contraction on `H` -/

/-- Complexified vectors and matrices. -/
noncomputable def uc : Fin d → ℂ := fun i => (u F i : ℂ)
noncomputable def vc : Fin d → ℂ := fun i => (F.ell i : ℂ)
noncomputable def Mc : Matrix (Fin d) (Fin d) ℂ := F.mat.map (Int.castRingHom ℂ)
/-- `B = M - β u vᵀ / ⟨v, u⟩`: `M` on `H = v^⊥`, `0` on `u`. -/
noncomputable def Bc : Matrix (Fin d) (Fin d) ℂ :=
  Mc F - ((F.beta / psiR F.ell (u F) : ℝ) : ℂ) • vecMulVec (uc F) (vc F)

lemma vc_dot_uc : vc F ⬝ᵥ uc F = (psiR F.ell (u F) : ℂ) := by
  simp only [vc, uc, dotProduct, psiR]; push_cast; rfl

lemma vc_vecMul_Mc : vc F ᵥ* Mc F = (F.beta : ℂ) • vc F := by
  ext j
  have h := congrArg (fun r : ℝ => (r : ℂ)) (hv_left F j)
  simp only [vecMul, dotProduct, vc, Mc, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
  push_cast at h
  exact h

lemma Mc_mulVec_uc : Mc F *ᵥ uc F = (F.beta : ℂ) • uc F := by
  ext i
  have h := congrArg (fun r : ℝ => (r : ℂ)) (hu_right F i)
  simp only [mulVec, dotProduct, uc, Mc, Matrix.map_apply, eq_intCast, Pi.smul_apply, smul_eq_mul]
  push_cast at h
  exact h

lemma vc_vecMul_Bc : vc F ᵥ* Bc F = 0 := by
  have hc : (psiR F.ell (u F) : ℂ) ≠ 0 := by exact_mod_cast huv F
  rw [Bc, Matrix.vecMul_sub, Matrix.vecMul_smul, vecMul_vecMulVec, vc_dot_uc, vc_vecMul_Mc]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  field_simp
  ring

lemma vc_dot_Bc (w : Fin d → ℂ) : vc F ⬝ᵥ (Bc F *ᵥ w) = 0 := by
  rw [Matrix.dotProduct_mulVec, vc_vecMul_Bc, zero_dotProduct]

lemma Bc_mulVec_of_dot (w : Fin d → ℂ) (hw : vc F ⬝ᵥ w = 0) : Bc F *ᵥ w = Mc F *ᵥ w := by
  rw [Bc, sub_mulVec, smul_mulVec, vecMulVec_mulVec, hw, MulOpposite.op_zero, zero_smul, smul_zero, sub_zero]

omit [NeZero d] in
lemma eigvec_of_mem_spectrum {A : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ w ≠ 0, A *ᵥ w = z • w := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  refine ⟨w, hw0, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hw
  exact hw.symm

omit [NeZero d] in
lemma mem_spectrum_of_eigvec {A : Matrix (Fin d) (Fin d) ℂ} {z : ℂ} {w : Fin d → ℂ} (hw0 : w ≠ 0)
    (h : A *ᵥ w = z • w) : z ∈ spectrum ℂ A := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨w, hw0, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]

/-- **The spectrum of `B` lies in the open unit disc.** -/
lemma norm_lt_one_of_mem_spectrum (z : ℂ) (hz : z ∈ spectrum ℂ (Bc F)) : ‖z‖ < 1 := by
  classical
  obtain ⟨w, hw0, hw⟩ := eigvec_of_mem_spectrum hz
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero]; exact zero_lt_one
  have hdot : vc F ⬝ᵥ w = 0 := by
    have h1 := vc_dot_Bc F w
    rw [hw, dotProduct_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hz0
  have hM : Mc F *ᵥ w = z • w := by rw [← Bc_mulVec_of_dot F w hdot, hw]
  have hspec : z ∈ spectrum ℂ (Mc F) := mem_spectrum_of_eigvec hw0 hM
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hspec
  have hcp : (Mc F).charpoly = F.mat.charpoly.map (Int.castRingHom ℂ) := Matrix.charpoly_map _ _
  rw [hcp] at hspec
  have hne : F.mat.charpoly.map (Int.castRingHom ℂ) ≠ 0 := (F.pisot.1.map _).ne_zero
  have hroot : z ∈ (F.mat.charpoly.map (Int.castRingHom ℂ)).roots := (Polynomial.mem_roots hne).mpr hspec
  by_cases hzβ : z = (F.beta : ℂ)
  · exfalso
    set φ : Module.End ℂ (Fin d → ℂ) := Matrix.toLin' (Mc F)
    have hle := LinearMap.finrank_eigenspace_le φ (F.beta : ℂ)
    rw [Matrix.charpoly_toLin', hcp, F.pisot.2.2.1] at hle
    have huE : uc F ∈ φ.eigenspace (F.beta : ℂ) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact Mc_mulVec_uc F
    have hwE : w ∈ φ.eigenspace (F.beta : ℂ) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← hzβ]; exact hM
    obtain ⟨b, hb⟩ := finrank_le_one_iff.mp hle
    obtain ⟨cu, hcu⟩ := hb ⟨uc F, huE⟩
    obtain ⟨cw, hcw⟩ := hb ⟨w, hwE⟩
    have hcu' : cu • (b : Fin d → ℂ) = uc F := congrArg Subtype.val hcu
    have hcw' : cw • (b : Fin d → ℂ) = w := congrArg Subtype.val hcw
    have huc0 : uc F ≠ 0 := fun h => by
      have := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      simp only [uc, Pi.zero_apply, Complex.ofReal_eq_zero] at this
      exact (u_pos F _).ne' this
    have hcu0 : cu ≠ 0 := fun h => huc0 (by rw [← hcu', h, zero_smul])
    have hw_eq : w = (cw / cu) • uc F := by
      rw [← hcu', smul_smul, div_mul_cancel₀ _ hcu0, hcw']
    rw [hw_eq, dotProduct_smul, vc_dot_uc, smul_eq_mul] at hdot
    have hc : (psiR F.ell (u F) : ℂ) ≠ 0 := by exact_mod_cast huv F
    have hcw0 : cw / cu = 0 := (mul_eq_zero.mp hdot).resolve_right hc
    exact hw0 (by rw [hw_eq, hcw0, zero_smul])
  · exact F.pisot.2.2.2 z hroot hzβ

section Gelfand

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Gelfand**: some power of `B` has `ℓ^∞` operator norm at most `1/2`. -/
lemma exists_pow_half : ∃ m : ℕ, 0 < m ∧ ‖Bc F ^ m‖ ≤ 1 / 2 := by
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.complete ℂ _
  have hρ : spectralRadius ℂ (Bc F) < 1 := by
    have := spectrum.spectralRadius_lt_of_forall_lt (Bc F) (r := 1) fun z hz => by
      have h := norm_lt_one_of_mem_spectrum F z hz
      exact_mod_cast h
    simpa using this
  obtain ⟨r, hρr, hr1⟩ := exists_between hρ
  have hrtop : r ≠ ⊤ := ne_top_of_lt hr1
  have hrlt : r.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hrtop ENNReal.one_ne_top).mpr hr1
    simpa using this
  have ht := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (Bc F)
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, ((‖Bc F ^ n‖₊ : NNReal) : ENNReal) ^ (1 / n : ℝ) < r :=
    ht (gt_mem_nhds hρr)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, r.toReal ^ n ≤ 1 / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hrlt).eventually
      (ge_mem_nhds (by norm_num))
  obtain ⟨n, h1, h2, hn⟩ := (hev1.and (hev2.and (Filter.eventually_ge_atTop 1))).exists
  refine ⟨n, hn, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : ((‖Bc F ^ n‖₊ : NNReal) : ENNReal) =
      (((‖Bc F ^ n‖₊ : NNReal) : ENNReal) ^ (1 / n : ℝ)) ^ n := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hn0, ENNReal.rpow_one]
  have hlt : ((‖Bc F ^ n‖₊ : NNReal) : ENNReal) < r ^ n := by
    rw [hx]; exact ENNReal.pow_lt_pow_left (by omega) h1
  have hlt' := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (ENNReal.pow_ne_top hrtop)).mpr hlt
  rw [ENNReal.coe_toReal, coe_nnnorm, ENNReal.toReal_pow] at hlt'
  linarith

/-! ### The adapted norm -/

/-- Real vectors as complex vectors. -/
def toC (x : Fin d → ℝ) : Fin d → ℂ := fun i => (x i : ℂ)

omit [NeZero d] in
lemma norm_toC (x : Fin d → ℝ) : ‖toC x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      rw [toC, Complex.norm_real]; exact norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      rw [← Complex.norm_real]; exact norm_le_pi_norm (toC x) i

omit [NeZero d] in
lemma toC_add (x y : Fin d → ℝ) : toC (x + y) = toC x + toC y := by ext i; simp [toC]
omit [NeZero d] in
lemma toC_neg (x : Fin d → ℝ) : toC (-x) = -toC x := by ext i; simp [toC]
omit [NeZero d] in
lemma toC_zero : toC (0 : Fin d → ℝ) = 0 := by ext i; simp [toC]
omit [NeZero d] in
lemma toC_continuous : Continuous (toC (d := d)) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

omit [NeZero d] in
lemma toC_mulVec (x : Fin d → ℝ) :
    toC (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * x j) = Mc F *ᵥ toC x := by
  ext i; simp [toC, Mc, mulVec, dotProduct]

omit [NeZero d] in
lemma vc_dot_toC (x : Fin d → ℝ) : vc F ⬝ᵥ toC x = (psiR F.ell x : ℂ) := by
  simp only [vc, toC, dotProduct, psiR]; push_cast; rfl

/-- The exponent `m` with `‖Bᵐ‖ ≤ 1/2`. -/
noncomputable def mE : ℕ := (exists_pow_half F).choose

lemma mE_pos : 0 < mE F := (exists_pow_half F).choose_spec.1

lemma mE_half : ‖Bc F ^ mE F‖ ≤ 1 / 2 := (exists_pow_half F).choose_spec.2

/-- `N(x) = Σ_{k<m} ‖Bᵏ π x‖`. -/
noncomputable def Nf (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (mE F), ‖Bc F ^ k *ᵥ toC (proj (u F) F.ell x)‖

/-- **The adapted norm** `normH x = Σ_{k<m} ‖Bᵏ π x‖ + |ψ x|`. -/
noncomputable def normH (x : Fin d → ℝ) : ℝ := Nf F x + |psiR F.ell x|

/-- `S = Σ_{k<m} ‖Bᵏ‖ + 1`. -/
noncomputable def Ssum : ℝ := ∑ k ∈ Finset.range (mE F), ‖Bc F ^ k‖ + 1

/-- The contraction factor `ν = 1 - 1/(2S)`. -/
noncomputable def nuC : ℝ := 1 - 1 / (2 * Ssum F)

lemma Ssum_ge_one : 1 ≤ Ssum F := by
  unfold Ssum; linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (mE F)) => norm_nonneg (Bc F ^ k)]

lemma nuC_nonneg : 0 ≤ nuC F := by
  have := Ssum_ge_one F
  unfold nuC; rw [sub_nonneg, div_le_one (by linarith)]; linarith

lemma nuC_lt_one : nuC F < 1 := by
  have := Ssum_ge_one F
  unfold nuC; have : 0 < 1 / (2 * Ssum F) := by positivity
  linarith

lemma Nf_nonneg (x : Fin d → ℝ) : 0 ≤ Nf F x := Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma Nf_le (x : Fin d → ℝ) : Nf F x ≤ (Ssum F - 1) * ‖proj (u F) F.ell x‖ := by
  unfold Nf Ssum
  rw [add_sub_cancel_right, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← norm_toC]
  exact Matrix.linfty_opNorm_mulVec _ _

lemma proj_le_Nf (x : Fin d → ℝ) : ‖proj (u F) F.ell x‖ ≤ Nf F x := by
  unfold Nf
  have h0 : (0 : ℕ) ∈ Finset.range (mE F) := Finset.mem_range.mpr (mE_pos F)
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => norm_nonneg (Bc F ^ k *ᵥ
    toC (proj (u F) F.ell x))) h0)
  rw [pow_zero, one_mulVec, norm_toC]

lemma proj_fixed_psi {x : Fin d → ℝ} (hx : proj (u F) F.ell x = x) : psiR F.ell x = 0 := by
  rw [← hx]; exact psiR_proj _ _ _ (huv F)

/-- **Contraction on `H`**. -/
lemma normH_contr (x : Fin d → ℝ) (hx : proj (u F) F.ell x = x) :
    normH F (fun i => ∑ j : Fin d, (F.mat i j : ℝ) * x j) ≤ nuC F * normH F x := by
  set y : Fin d → ℝ := fun i => ∑ j : Fin d, (F.mat i j : ℝ) * x j with hy
  have hψx := proj_fixed_psi F hx
  have hψy : psiR F.ell y = 0 := by rw [hy, psiR_mulVec F, hψx, mul_zero]
  have hpy : proj (u F) F.ell y = y := by rw [hy, proj_mulVec_real F, hx]
  set w := toC x with hw
  have hdot : vc F ⬝ᵥ w = 0 := by rw [hw, vc_dot_toC, hψx, Complex.ofReal_zero]
  have hyw : toC y = Bc F *ᵥ w := by rw [hy, toC_mulVec, Bc_mulVec_of_dot F w hdot]
  have hNy : Nf F y = ∑ k ∈ Finset.range (mE F), ‖Bc F ^ (k + 1) *ᵥ w‖ := by
    unfold Nf
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpy, hyw, Matrix.mulVec_mulVec, ← pow_succ]
  have hNx : Nf F x = ∑ k ∈ Finset.range (mE F), ‖Bc F ^ k *ᵥ w‖ := by
    unfold Nf; rw [hx]
  have hshift := Finset.sum_range_succ' (fun k => ‖Bc F ^ k *ᵥ w‖) (mE F)
  have htop := Finset.sum_range_succ (fun k => ‖Bc F ^ k *ᵥ w‖) (mE F)
  have hm : ‖Bc F ^ mE F *ᵥ w‖ ≤ ‖x‖ / 2 := by
    calc ‖Bc F ^ mE F *ᵥ w‖ ≤ ‖Bc F ^ mE F‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ 1 / 2 * ‖w‖ := mul_le_mul_of_nonneg_right (mE_half F) (norm_nonneg _)
      _ = ‖x‖ / 2 := by rw [hw, norm_toC]; ring
  have h0 : ‖Bc F ^ 0 *ᵥ w‖ = ‖x‖ := by rw [pow_zero, one_mulVec, hw, norm_toC]
  have hle : Nf F y ≤ Nf F x - ‖x‖ / 2 := by
    rw [hNy, hNx]; rw [h0] at hshift; linarith
  have hS := Ssum_ge_one F
  have hNxle : Nf F x ≤ Ssum F * ‖x‖ := by
    have := Nf_le F x; rw [hx] at this
    nlinarith [norm_nonneg x]
  unfold normH
  rw [hψy, hψx, abs_zero, add_zero, add_zero]
  unfold nuC
  have hpos : 0 < 2 * Ssum F := by linarith
  have : Nf F x / (2 * Ssum F) ≤ ‖x‖ / 2 := by
    rw [div_le_iff₀ hpos]; nlinarith [norm_nonneg x]
  have e : (1 - 1 / (2 * Ssum F)) * Nf F x = Nf F x - Nf F x / (2 * Ssum F) := by ring
  rw [e]; linarith

lemma normH_continuous : Continuous (normH F) := by
  have hproj : Continuous (proj (u F) F.ell) := by
    have hψ : Continuous (psiR F.ell) := continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i)
    exact continuous_id.sub ((hψ.div_const _).smul continuous_const)
  refine Continuous.add (continuous_finsetSum _ fun k _ => ?_) ?_
  · exact (Continuous.matrix_mulVec continuous_const (toC_continuous.comp hproj)).norm
  · exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).abs

lemma normH_zero : normH F 0 = 0 := by
  have : proj (u F) F.ell 0 = 0 := by ext; simp [proj, psiR]
  simp [normH, Nf, this, toC_zero, psiR]

lemma normH_nonneg (x : Fin d → ℝ) : 0 ≤ normH F x := add_nonneg (Nf_nonneg F x) (abs_nonneg _)

lemma proj_neg' (x : Fin d → ℝ) : proj (u F) F.ell (-x) = -proj (u F) F.ell x := by
  have := proj_smul' (u F) F.ell x (-1); simpa using this

lemma normH_neg (x : Fin d → ℝ) : normH F (-x) = normH F x := by
  have hψ : psiR F.ell (-x) = -psiR F.ell x := by simp [psiR]
  simp only [normH, Nf, proj_neg', toC_neg, mulVec_neg, norm_neg, hψ, abs_neg]

lemma normH_add (x y : Fin d → ℝ) : normH F (x + y) ≤ normH F x + normH F y := by
  have hψ : psiR F.ell (x + y) = psiR F.ell x + psiR F.ell y := by
    simp [psiR, mul_add, Finset.sum_add_distrib]
  have hN : Nf F (x + y) ≤ Nf F x + Nf F y := by
    unfold Nf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [proj_add, toC_add, mulVec_add]; exact norm_add_le _ _
  unfold normH; rw [hψ]; linarith [abs_add_le (psiR F.ell x) (psiR F.ell y)]

lemma normH_eq_zero (x : Fin d → ℝ) (h : normH F x = 0) : x = 0 := by
  have h1 := Nf_nonneg F x
  have h2 := abs_nonneg (psiR F.ell x)
  have hN : Nf F x = 0 := by unfold normH at h; linarith
  have hψ : psiR F.ell x = 0 := by unfold normH at h; exact abs_eq_zero.mp (by linarith)
  have hp : proj (u F) F.ell x = 0 := by
    have := proj_le_Nf F x; rw [hN] at this; exact norm_le_zero_iff.mp this
  exact xi_injective (u F) F.ell x hp hψ

lemma normH_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH F x := by
  refine ⟨1 + ‖u F‖ / |psiR F.ell (u F)|, by positivity, fun x => ?_⟩
  have hx : x = proj (u F) F.ell x + (psiR F.ell x / psiR F.ell (u F)) • u F := by
    simp only [proj]; abel
  have h1 : ‖x‖ ≤ ‖proj (u F) F.ell x‖ + |psiR F.ell x| * (‖u F‖ / |psiR F.ell (u F)|) := by
    conv_lhs => rw [hx]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_div]; ring_nf; rfl
  have h2 := proj_le_Nf F x
  have hK : 0 ≤ ‖u F‖ / |psiR F.ell (u F)| := by positivity
  unfold normH
  nlinarith [Nf_nonneg F x, abs_nonneg (psiR F.ell x)]

lemma normH_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH F x ≤ C₂ * ‖x‖ := by
  obtain ⟨K, hK0, hK⟩ := norm_proj_sub_le (u F) F.ell
  have hS := Ssum_ge_one F
  set V := ∑ i, |F.ell i|
  refine ⟨(Ssum F - 1) * (1 + K) + V, by
    have : 0 ≤ V := Finset.sum_nonneg fun i _ => abs_nonneg _
    nlinarith, fun x => ?_⟩
  have hp : ‖proj (u F) F.ell x‖ ≤ (1 + K) * ‖x‖ := by
    have := hK x
    calc ‖proj (u F) F.ell x‖ = ‖(proj (u F) F.ell x - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖proj (u F) F.ell x - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ (1 + K) * ‖x‖ := by linarith
  have hψ : |psiR F.ell x| ≤ V * ‖x‖ := by
    unfold psiR
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (abs_nonneg _)
  have hN := Nf_le F x
  unfold normH
  have : (Ssum F - 1) * ‖proj (u F) F.ell x‖ ≤ (Ssum F - 1) * ((1 + K) * ‖x‖) :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  nlinarith [norm_nonneg x]

end Gelfand

/-! ### The prefix constant and the primitivity exponent -/

/-- `c₁`: the sum of `normH (π l(t))` over all proper prefixes `t` of all images. -/
noncomputable def c1 : ℝ :=
  ∑ s : F.ι, ∑ b : Fin d, ∑ k ∈ Finset.range ((F.subst s).iter 1 b).length,
    normH F (proj (u F) F.ell (fun i => (ab (((F.subst s).iter 1 b).take k) i : ℝ)))

lemma c1_nonneg : 0 ≤ c1 F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    normH_nonneg F _

/-- The terms of `c₁`. -/
noncomputable def c1term (s : F.ι) (b : Fin d) (k : ℕ) : ℝ :=
  normH F (proj (u F) F.ell (fun i => (ab (((F.subst s).iter 1 b).take k) i : ℝ)))

lemma c1_eq : c1 F = ∑ s : F.ι, ∑ b : Fin d,
    ∑ k ∈ Finset.range ((F.subst s).iter 1 b).length, c1term F s b k := rfl

lemma hproper (s : F.ι) (b : Fin d) (t : List (Fin d))
    (ht : t <+: (F.subst s).iter 1 b) (hne : t ≠ (F.subst s).iter 1 b) :
    normH F (proj (u F) F.ell (fun i => (ab t i : ℝ))) ≤ c1 F := by
  classical
  have htake : t = ((F.subst s).iter 1 b).take t.length := List.prefix_iff_eq_take.mp ht
  have hlt : t.length < ((F.subst s).iter 1 b).length := by
    rcases lt_or_eq_of_le ht.length_le with h | h
    · exact h
    · exact absurd (by rw [htake, h, List.take_length]) hne
  have hnn : ∀ s b k, 0 ≤ c1term F s b k := fun _ _ _ => normH_nonneg F _
  have h1 : normH F (proj (u F) F.ell (fun i => (ab t i : ℝ))) = c1term F s b t.length :=
    congrArg (fun t' => normH F (proj (u F) F.ell (fun i => (ab t' i : ℝ)))) htake
  rw [h1, c1_eq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s' => ∑ b' : Fin d,
    ∑ k ∈ Finset.range ((F.subst s').iter 1 b').length, c1term F s' b' k)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
    (Finset.mem_univ s))
  refine le_trans ?_ (Finset.single_le_sum (f := fun b' =>
    ∑ k ∈ Finset.range ((F.subst s).iter 1 b').length, c1term F s b' k)
    (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _) (Finset.mem_univ b))
  exact Finset.single_le_sum (f := fun k => c1term F s b k) (fun _ _ => hnn _ _ _)
    (Finset.mem_range.mpr hlt)

omit [NeZero d] in
lemma mat_isPrimitive : F.mat.IsPrimitive := by
  obtain ⟨s₀⟩ := F.nonemptyι
  have h := Subst.invertiblePisot_isPrimitive (σ := F.subst s₀)
    ⟨by rw [F.same_mat s₀]; exact F.nonsingular,
     F.beta, by rw [F.same_mat s₀]; exact F.pisot⟩
  rwa [F.same_mat s₀] at h

/-- The primitivity exponent `n₀`. -/
noncomputable def n0 : ℕ := (mat_isPrimitive F).exists_pos_pow.choose

lemma pow_nonneg' (r : ℕ) (i j : Fin d) : 0 ≤ (F.mat ^ r) i j := by
  induction r generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (mat_nonneg F l j)

lemma pow_pos_of_ge {m : ℕ} (hm : n0 F ≤ m) (j k : Fin d) : 0 < (F.mat ^ m) j k := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hpos := (mat_isPrimitive F).exists_pos_pow.choose_spec.2
  have hdet : F.mat.det ≠ 0 := by exact F.nonsingular
  have hcol : ∃ l, (F.mat ^ r) l k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (F.mat ^ r).det = 0 := Matrix.det_eq_zero_of_column_eq_zero k hall
    rw [Matrix.det_pow] at h0
    exact pow_ne_zero r hdet h0
  obtain ⟨l, hl⟩ := hcol
  have hl' : 0 < (F.mat ^ r) l k := lt_of_le_of_ne (pow_nonneg' F r l k) (Ne.symm hl)
  rw [pow_add, Matrix.mul_apply]
  calc (0 : ℤ) < (F.mat ^ n0 F) j l * (F.mat ^ r) l k := mul_pos (hpos j l) hl'
    _ ≤ ∑ x : Fin d, (F.mat ^ n0 F) j x * (F.mat ^ r) x k :=
        Finset.single_le_sum (fun x _ => mul_nonneg (pow_nonneg' F _ j x) (pow_nonneg' F r x k))
          (Finset.mem_univ l)

lemma hprim (σ' : ℕ → F.ι) (m : ℕ) (hm : n0 F ≤ m) (j k : Fin d) : j ∈ segWord F σ' 0 m k := by
  have h := congrFun (segWord_ab F σ' 0 m k) j
  have hcnt : ((segWord F σ' 0 m k).count j : ℤ) = (F.mat ^ m) j k := by
    have e : ((F.mat ^ m) *ᵥ Pi.single k 1) j = (F.mat ^ m) j k := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← e, ← h]; rfl
  have hp := pow_pos_of_ge F hm j k
  have hc : 0 < (segWord F σ' 0 m k).count j := by rw [← hcnt] at hp; exact_mod_cast hp
  exact List.count_pos_iff.mp hc

end Canonical

/-- **The canonical geometric context** of a compatible family. -/
noncomputable def canonicalCtx {d : ℕ} [NeZero d] (F : Family d) :
    SadicGeomContext d F where
  u := Canonical.u F
  positive := Canonical.u_pos F
  v := F.ell
  hv_pos := Canonical.ell_pos F
  hv_left := Canonical.hv_left F
  hu_right := Canonical.hu_right F
  hβ := F.pisot.2.1
  huv := Canonical.huv F
  normH := Canonical.normH F
  hnorm_cont := Canonical.normH_continuous F
  hnorm_zero := Canonical.normH_zero F
  hnorm_nonneg := Canonical.normH_nonneg F
  hnorm_neg := Canonical.normH_neg F
  hnorm_eq_zero := Canonical.normH_eq_zero F
  hnorm_coercive := Canonical.normH_coercive F
  hnorm_upper := Canonical.normH_upper F
  hnorm_add := Canonical.normH_add F
  nu := Canonical.nuC F
  c₁ := Canonical.c1 F
  hnu0 := Canonical.nuC_nonneg F
  hnu1 := Canonical.nuC_lt_one F
  hc₁ := Canonical.c1_nonneg F
  hcomm := Canonical.hcomm F
  hcontr := Canonical.normH_contr F
  hproper := Canonical.hproper F
  n₀ := Canonical.n0 F
  hprim := Canonical.hprim F

end PisotSpec.AdelicSadic
