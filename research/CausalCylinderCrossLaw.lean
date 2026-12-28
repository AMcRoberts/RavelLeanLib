import research.CausalCylinderMomentumLaw
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace S
open Foundations.Substitutions.YangMills.Spectral
abbrev Model (μ : Measure Spacetime) := Lp ℂ 2 μ
variable {μ ν : Measure Spacetime}

theorem char_sum (m n : Measure Spacetime) [IsFiniteMeasure m] [IsFiniteMeasure n] (a : Spacetime) :
    charFun (m+n) a = charFun m a + charFun n a := by
  have int (ρ : Measure Spacetime) [IsFiniteMeasure ρ] :
      Integrable (fun x => Complex.exp (↑⟪x,a⟫_ℝ * Complex.I)) ρ :=
    (integrable_const (1:ℝ)).mono (by fun_prop) (by simp [Complex.norm_exp])
  exact integral_add_measure (int m) (int n)

theorem reverse (x y : Model μ) (a : Spacetime) :
    ⟪y,translation μ a x⟫_ℂ = star ⟪x,translation μ (-a) y⟫_ℂ := by
  let U : Model μ →ₗᵢ[ℂ] Model μ :=
    { toLinearMap := (translation μ a).toLinearMap
      norm_map' := move_norm μ a }
  have h := U.inner_map_map x (translation μ (-a) y)
  change ⟪translation μ a x,translation μ a (translation μ (-a) y)⟫_ℂ = _ at h
  rw [← ContinuousLinearMap.comp_apply,translation_add,add_neg_cancel,translation_zero,
    ContinuousLinearMap.id_apply] at h
  rw [← h]
  exact (inner_conj_symm _ _).symm

attribute [local instance] Foundations.Substitutions.YangMills.Spectral.finite

theorem both {x y : Model μ} {u v : Model ν}
    (h : ∀ a, ⟪x,translation μ a y⟫_ℂ = ⟪u,translation ν a v⟫_ℂ)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    ⟪x,projection μ s y⟫_ℂ + ⟪y,projection μ s x⟫_ℂ =
    ⟪u,projection ν s v⟫_ℂ + ⟪v,projection ν s u⟫_ℂ := by
  have eq : Foundations.Substitutions.YangMills.Spectral.diagonal μ (x+y) + (Foundations.Substitutions.YangMills.Spectral.diagonal ν u + Foundations.Substitutions.YangMills.Spectral.diagonal ν v) =
      Foundations.Substitutions.YangMills.Spectral.diagonal ν (u+v) + (Foundations.Substitutions.YangMills.Spectral.diagonal μ x + Foundations.Substitutions.YangMills.Spectral.diagonal μ y) := by
    apply Measure.ext_of_charFun
    funext a
    have back := (reverse x y a).trans ((congrArg star (h (-a))).trans (reverse u v a).symm)
    simp only [char_sum,Foundations.Substitutions.YangMills.Spectral.representation,
      map_add,inner_add_left,inner_add_right,h a,back]
    ring
  have e := congrArg (fun m : Measure Spacetime => (m.real s : ℂ)) eq
  simp only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    Complex.ofReal_add,diagonal_identity _ hs,map_add,inner_add_left,inner_add_right] at e
  exact add_left_cancel (a := ⟪x,projection μ s x⟫_ℂ + ⟪y,projection μ s y⟫_ℂ +
    ⟪u,projection ν s u⟫_ℂ + ⟪v,projection ν s v⟫_ℂ) (by
      convert e using 1 <;> ring)

theorem transfer {x y : Model μ} {u v : Model ν}
    (h : ∀ a, ⟪x,translation μ a y⟫_ℂ = ⟪u,translation ν a v⟫_ℂ)
    {s : Set Spacetime} (hs : MeasurableSet s) :
    ⟪x,projection μ s y⟫_ℂ = ⟪u,projection ν s v⟫_ℂ := by
  have scaled (a : Spacetime) :
      ⟪x,translation μ a (Complex.I • y)⟫_ℂ =
      ⟪u,translation ν a (Complex.I • v)⟫_ℂ := by
    rw [map_smul,map_smul,inner_smul_right,inner_smul_right,h]
  have sub := both scaled hs
  simp only [map_smul,inner_smul_right,inner_smul_left,Complex.conj_I,neg_mul,
    ← sub_eq_add_neg,← mul_sub] at sub
  have diff := mul_left_cancel₀ Complex.I_ne_zero sub
  have sum := both h hs
  exact mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0) (by
    convert congrArg₂ (· + ·) sum diff using 1 <;> ring)

end S
#print axioms S.transfer

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

