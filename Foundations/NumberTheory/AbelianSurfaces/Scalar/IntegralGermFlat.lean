/- Ravel Project, various models
**Flat kernels are saturated: the division half of (S).**

* `mem_map_of_smul_mem_map_of_flat`: if `S` is flat over `R` and `R ⧸ I` is a domain, then
  `I S` is saturated: `c ∉ I`, `c x ∈ I S ⇒ x ∈ I S` (`S ⧸ I S = (R ⧸ I) ⊗ S` is flat over the
  domain `R ⧸ I`, so multiplication by `c` stays injective).
* `flat_kernel_cotangent`: with augmentations `I_R`, `I_S` over `O` (`S = O + I_S`), a function
  some nonzero multiple of which vanishes on the formal kernel `S ⧸ I_R S` is `≡ φ(y) mod I_S^2`
  with `y ∈ I_R`: its differential lies in the pulled-back cotangent.
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralGermDivision
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open TensorProduct

section FlatSaturation
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem mem_map_of_smul_mem_map_of_flat [Module.Flat R S] (I : Ideal R) [IsDomain (R ⧸ I)]
    {c : R} (hc : c ∉ I) {x : S} (hx : algebraMap R S c * x ∈ I.map (algebraMap R S)) :
    x ∈ I.map (algebraMap R S) := by
  let f : (R ⧸ I) →ₗ[R] (R ⧸ I) := c • LinearMap.id
  have hf : Function.Injective f := by
    intro a b hab
    have hmk : Ideal.Quotient.mk I c ≠ 0 := by
      rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    change c • a = c • b at hab
    rw [Algebra.smul_def, Algebra.smul_def] at hab
    exact mul_left_cancel₀ hmk hab
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := S) f hf
  have hmem : c • x ∈ I • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map, Algebra.smul_def]; exact hx
  have h0 : (1 : R ⧸ I) ⊗ₜ[R] (c • x) = 0 := by
    rw [← quotTensorEquivQuotSMul_symm_mk I (c • x),
      (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
  have h1 : f.rTensor S ((1 : R ⧸ I) ⊗ₜ[R] x) = f.rTensor S 0 := by
    rw [LinearMap.rTensor_tmul, map_zero]
    change (c • (1 : R ⧸ I)) ⊗ₜ[R] x = 0
    rw [TensorProduct.smul_tmul, h0]
  have h2 := congrArg (quotTensorEquivQuotSMul S I) (hinj h1)
  rw [map_zero, ← quotTensorEquivQuotSMul_symm_mk I x, LinearEquiv.apply_symm_apply,
    Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h2
  exact h2

/-- **Flatness gives Link 2 at the cotangent level.** -/
theorem flat_kernel_cotangent {O : Type*} [CommRing O] [Algebra O R] [Algebra O S]
    [IsScalarTower O R S] [Module.Flat R S] (IR : Ideal R) [IsDomain (R ⧸ IR)] (IS : Ideal S)
    (hmap : ∀ y ∈ IR, algebraMap R S y ∈ IS)
    (haug : ∀ s : S, ∃ c : O, s - algebraMap O S c ∈ IS) {c : R} (hc : c ∉ IR) {x : S}
    (hx : algebraMap R S c * x ∈ IR.map (algebraMap R S)) :
    ∃ y ∈ IR, x - algebraMap R S y ∈ IS ^ 2 :=
  (mem_map_sup_sq_iff (IsScalarTower.toAlgHom O R S) IR IS hmap haug).mp
    (Submodule.mem_sup_left (mem_map_of_smul_mem_map_of_flat IR hc hx))

end FlatSaturation

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
