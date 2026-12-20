/- Ravel Project, various models
Apply the Pisot annihilator theorem to the dual of the inflation
difference. The coefficient is tested on all slow closed chains. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.WidthComparison
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan Matrix
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "V" => Fin n → ℝ
local notation "F" => Module.Dual ℝ (V)

def physicalForm (u : V) : F := Fintype.linearCombination ℝ u

theorem form_eval (u y : V) : physicalForm u y = ∑ i, u i * y i := by
  simp [physicalForm,Fintype.linearCombination_apply,mul_comm]

theorem length_drift (len : sigma.LengthVec beta ell) :
    pullDifference (inflationOp sigma beta) (physicalForm ell) =
      (beta^2-1) • physicalForm ell := by
  apply LinearMap.ext
  intro v
  change physicalForm ell (beta • ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v) - v) =
    (beta^2-1) * physicalForm ell v
  rw [map_sub,map_smul,smul_eq_mul,form_eval,form_eval]
  have h : (∑ a, ell a * ((sigma.mat.map (Int.castRingHom ℝ)) *ᵥ v) a) =
      beta * ∑ b, ell b * v b := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (∑ a, ell a * (sigma.mat a i : ℝ)) * v i := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
      _ = _ := by rw [← len.2]; ring
  rw [h]
  ring

theorem pisot_dual (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell)
    (f : F) (kill : ∀ X, bd X = 0 → Slow sigma beta X → f (moment ell X) = 0) :
    ∃ c : ℝ, f = c • physicalForm ell := by
  have h0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro z
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff,z,mul_zero]
  have irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [Matrix.charpoly_map]
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp
      (irreducible_of_pisot pisot h0)
  let u := fun a => f (Pi.single a 1)
  have rep (y : V) : f y = ∑ a, u a * y a := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have t : (Pi.single a (y a) : V) = y a • Pi.single a 1 := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [t,map_smul,smul_eq_mul,mul_comm]
  obtain ⟨c,hc⟩ := NoRealTrap.only_length hn pisot irr len u
    (fun X closed slow => (rep _).symm.trans (kill X closed slow))
  refine ⟨c,LinearMap.ext fun y => ?_⟩
  rw [rep,hc,LinearMap.smul_apply,form_eval,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

theorem error_annihilator (hn : 3 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell) (f : F) :
    (∀ X, bd X = 0 → Slow sigma beta X →
      f (moment ell (infl sigma 1 X) - moment ell X) = 0) ↔
    ∃ c : ℝ, f = c • physicalForm ell := by
  constructor
  · intro kill
    let L := inflationOp sigma beta
    obtain ⟨c,hc⟩ := pisot_dual (by omega) pisot det len (pullDifference L f)
      (fun X cl s => by
        have e := kill X cl s
        rw [inflation_moment len 1 cl,pow_one,pow_one] at e
        exact e)
    have nz : beta^2-1 ≠ 0 := by nlinarith [pisot.2.1]
    refine ⟨c/(beta^2-1),?_⟩
    have onto := LinearMap.surjective_of_injective (drift_injective hn pisot det)
    have e : pullDifference L f = pullDifference L ((c/(beta^2-1)) • physicalForm ell) := by
      rw [hc,map_smul,length_drift len,smul_smul,div_mul_cancel₀ _ nz]
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := onto x
    exact DFunLike.congr_fun e y
  · rintro ⟨c,rfl⟩ X cl _
    have ci : bd (infl sigma 1 X) = 0 := by rw [bd_infl,cl,map_zero]
    rw [LinearMap.smul_apply,map_sub,form_eval,form_eval,moment_len ell ci,moment_len ell cl,
      sub_self,smul_zero]

theorem length_subtraction (ell : V) (X : Fin n → Lau n) (cl : bd X = 0)
    (f : F) (c : ℝ) :
    (f - c • physicalForm ell) (moment ell X) = f (moment ell X) := by
  rw [LinearMap.sub_apply,LinearMap.smul_apply,form_eval,moment_len ell cl,smul_zero,sub_zero]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
