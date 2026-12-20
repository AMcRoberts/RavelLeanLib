/- Ravel Project, various models
Actual good-place indexing and a common absolute Frobenius element for
all coefficient primes. Independence of the lift on unramified systems
is separated from existence. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AbsoluteFrobenius
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfacePoints

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField
noncomputable section

variable (F : Type) [Field F] [NumberField F]

abbrev Place := {P : Ideal (𝓞 F) // P.IsMaximal}

def cardinal (v : Place F) := Nat.card (𝓞 F ⧸ v.val)

theorem cardinal_gt_one (v : Place F) : 1 < cardinal F v := by
  have : v.val.IsMaximal := v.property
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.val)
  rw [cardinal,Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

section
variable [Algebra F Closure]
local instance integerAlgebra : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance integerTower : IsScalarTower (𝓞 F) F Closure :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

abbrev IntegersAbove := integralClosure (𝓞 F) Closure

omit [NumberField F] in
theorem inj_base : Function.Injective (algebraMap (𝓞 F) Closure) :=
  (algebraMap F Closure).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 F) F)

local instance galoisAbove : IsGalois F Closure := by
  have alg : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure ℚ Closure := ⟨inferInstance,alg⟩
  have : IsGalois ℚ Closure := (isGalois_iff ..).mpr ⟨inferInstance,inferInstance⟩
  exact IsGalois.tower_top_of_isGalois ℚ F Closure

local instance aboveFraction : IsFractionRing (IntegersAbove F) Closure := by
  have : Algebra.IsAlgebraic (𝓞 F) Closure :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff (𝓞 F) F Closure).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  exact integralClosure.isFractionRing_of_algebraic
    (fun x h => inj_base F (h.trans (map_zero _).symm))

omit [NumberField F] in
theorem above_prime (v : Place F) :
    ∃ Q : Ideal (IntegersAbove F), Q.IsMaximal ∧ Q.LiesOver v.val := by
  have : v.val.IsMaximal := v.property
  have : FaithfulSMul (𝓞 F) (IntegersAbove F) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    exact fun x y e => inj_base F (congrArg Subtype.val e)
  exact Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.val

def IsArithmetic (v : Place F) (g : Galois) : Prop :=
  (∀ x : F, g (algebraMap F Closure x) = algebraMap F Closure x) ∧
  ∃ Q : Ideal (IntegersAbove F), Q.IsMaximal ∧ Q.LiesOver v.val ∧
    ∀ x : IntegersAbove F, ∃ y : IntegersAbove F,
      y.val = g x.val ∧ y - x^(cardinal F v) ∈ Q

theorem arithmetic_exists (v : Place F) : ∃ g : Galois, IsArithmetic F v g := by
  have : v.val.IsMaximal := v.property
  obtain ⟨Q,m,l⟩ := above_prime F v
  obtain ⟨σ,h⟩ := Frobenius.absolute (𝓞 F) F Closure (IntegersAbove F) v.val Q
  refine ⟨σ.restrictScalars ℚ,fun x => σ.commutes x,Q,m,l,fun x => ?_⟩
  exact ⟨galRestrict (𝓞 F) F Closure (IntegersAbove F) σ x,
    algebraMap_galRestrict_apply (𝓞 F) σ x,h x⟩

def geometricFrob (v : Place F) : Galois := (arithmetic_exists F v).choose⁻¹

theorem geometric_spec (v : Place F) : IsArithmetic F v (geometricFrob F v)⁻¹ := by
  rw [geometricFrob,inv_inv]
  exact (arithmetic_exists F v).choose_spec

theorem arithmetic_on_roots (v : Place F) (g : Galois) (hg : IsArithmetic F v g)
    (z : Closure) (n : ℕ) (hz : z^n = 1) (good : (n : 𝓞 F) ∉ v.val) :
    g z = z^(cardinal F v) := by
  obtain ⟨base,Q,m,l,h⟩ := hg
  let σ : Gal(Closure/F) := { g.toRingEquiv with commutes' := base }
  let f := (galRestrict (𝓞 F) F Closure (IntegersAbove F) σ).toAlgHom
  have spec : f.IsArithFrobAt Q := by
    intro x
    obtain ⟨y,hy,e⟩ := h x
    have eq : f x = y := Subtype.ext ((algebraMap_galRestrict_apply (𝓞 F) σ x).trans hy.symm)
    change f x - x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q
    rw [eq,← Ideal.over_def Q v.val]
    exact e
  have pos : 0 < n := Nat.pos_of_ne_zero fun e => good (by rw [e]; simp)
  let t : IntegersAbove F := ⟨z,IsIntegral.of_pow pos (by rw [hz]; exact isIntegral_one)⟩
  have e : t^n = 1 := Subtype.ext hz
  have ng : (n : IntegersAbove F) ∉ Q := by
    simpa only [Ideal.mem_of_liesOver Q v.val,map_natCast] using good
  have r := spec.apply_of_pow_eq_one e ng
  rw [← Ideal.over_def Q v.val] at r
  exact (algebraMap_galRestrict_apply (𝓞 F) σ t).symm.trans (congrArg Subtype.val r)

theorem geometric_on_roots (v : Place F) (z : Closure) (n : ℕ)
    (hz : z^n = 1) (good : (n : 𝓞 F) ∉ v.val) :
    ((geometricFrob F v) z)^(cardinal F v) = z := by
  have h := arithmetic_on_roots F v _ (geometric_spec F v) z n hz good
  calc
    _ = geometricFrob F v (z ^ cardinal F v) := (map_pow _ _ _).symm
    _ = z := by rw [← h]; exact AlgEquiv.apply_symm_apply _ _

theorem geometric_prime_power (v : Place F) (p k : ℕ) (good : (p : 𝓞 F) ∉ v.val)
    (z : Closure) (hz : z^(p^k) = 1) :
    ((geometricFrob F v) z)^(cardinal F v) = z := by
  have : v.val.IsMaximal := v.property
  apply geometric_on_roots F v z _ hz
  rw [Nat.cast_pow]
  exact fun e => good ((inferInstance : v.val.IsPrime).mem_of_pow_mem _ e)
end

/-- One embedding for a field, shared by every place and every coefficient prime. -/
def intoClosure : F →ₐ[ℚ] Closure := IsAlgClosed.lift

def chosenFrob (v : Place F) : Galois :=
  letI : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
  geometricFrob F v

theorem chosen_spec (v : Place F) :
    letI : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
    IsArithmetic F v (chosenFrob F v)⁻¹ := by
  let : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
  exact geometric_spec F v

theorem chosen_prime_power (v : Place F) (p k : ℕ) (good : (p : 𝓞 F) ∉ v.val)
    (z : Closure) (hz : z^(p^k) = 1) :
    ((chosenFrob F v) z)^(cardinal F v) = z := by
  let : Algebra F Closure := (intoClosure F).toRingHom.toAlgebra
  exact geometric_prime_power F v p k good z hz

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
