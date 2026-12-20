/- Ravel Project, various models
Krull continuity of integral and rational contravariant Tate matrices.
Equality of the finite readings is tested on geometric points. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GeometricStabilizer
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceIntegral
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Topology Filter
open scoped CategoryTheory.MonObj
noncomputable section

variable {p : ℕ} [Fact p.Prime] {M I : Type} [AddCommGroup M]
    [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
theorem coord_eq (b : Module.Basis I ℤ_[p] (Tate.ModuleAt p M))
    (n : ℕ) (x y : Tate.ModuleAt p M) (h : x.val n = y.val n) (j : I) :
    PadicInt.toZModPow n (b.repr x j) = PadicInt.toZModPow n (b.repr y j) := by
  obtain ⟨z,hz⟩ := (Tate.kernel (x-y) n).mp (sub_eq_zero.mpr h)
  have e := congrArg (fun a => b.repr a j) hz
  simp only [map_smul,map_sub,Finsupp.smul_apply,Finsupp.sub_apply,smul_eq_mul] at e
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact ⟨_,e.symm⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    (b : Module.Basis I ℤ_[p] (Integral A p))

theorem point_orbit (g : Galois) (x : Points A) :
    ∀ᶠ h in 𝓝 g, action A h x = action A g x := by
  have cont : Continuous (fun h : Galois => g⁻¹*h) := by fun_prop
  have near : Tendsto (fun h : Galois => g⁻¹*h) (𝓝 g) (𝓝 1) := by
    simpa using cont.tendsto g
  filter_upwards [near.eventually (point_fixed A x)] with h hh
  have e := congrArg (fun z => action A g z) hh
  change (action A g * action A (g⁻¹*h)) x = action A g x at e
  rwa [← map_mul,mul_inv_cancel_left] at e

theorem matrix_local (n : ℕ) (g : Galois) :
    ∀ᶠ h in 𝓝 g,
      (integralDual b (action A) h).map (PadicInt.toZModPow n) =
      (integralDual b (action A) g).map (PadicInt.toZModPow n) := by
  have fixed : ∀ᶠ h in 𝓝 g, ∀ i, action A h⁻¹ ((b i).val n) =
      action A g⁻¹ ((b i).val n) := by
    apply eventually_all.mpr
    intro i
    exact (continuous_inv.tendsto g).eventually (point_orbit A _ _)
  filter_upwards [fixed] with h hh
  ext i j
  change PadicInt.toZModPow n (LinearMap.toMatrix b b (integralAction A p h⁻¹) j i) =
    PadicInt.toZModPow n (LinearMap.toMatrix b b (integralAction A p g⁻¹) j i)
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  exact coord_eq b n _ _ (hh i) j

theorem continuous_integral : Continuous (integralDual b (action A)) := by
  apply continuous_matrix
  intro i j
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt p pos
  filter_upwards [matrix_local A b n g] with h he
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]
  exact congrArg (fun a => a i j) he

theorem continuous_rational : Continuous (matrixAction b (action A)) := by
  apply continuous_matrix
  intro i j
  simp_rw [← scalar_extension,Matrix.map_apply]
  exact continuous_subtype_val.comp ((continuous_integral A b).matrix_elem i j)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
