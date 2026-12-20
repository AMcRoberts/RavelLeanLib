/- Ravel Project, various models
Restriction at a finite place, including its exact inertia discrepancy.
Residue degrees and the rational lift are constructed, not supplied. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitGrowth
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PlaceIndependence
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField Matrix
noncomputable section
variable (F : Type) [Field F] [NumberField F]

abbrev below (v : Place F) := v.val.under ℤ
def rationalNorm (v : Place F) := Nat.card (ℤ ⧸ below F v)

attribute [local instance] Ideal.Quotient.field in
theorem residue_degree (v : Place F) :
    ∃ f : ℕ, 0 < f ∧ cardinal F v = rationalNorm F v ^ f := by
  have : v.val.IsMaximal := v.property
  have : (below F v).IsMaximal := Ideal.IsMaximal.under _ _
  let := Ideal.Quotient.algebraQuotientOfLEComap
    (show below F v ≤ Ideal.comap (algebraMap ℤ (𝓞 F)) v.val from le_rfl)
  let := Fintype.ofFinite (𝓞 F ⧸ v.val)
  have : Finite (ℤ ⧸ below F v) :=
    Finite.of_injective _ (algebraMap (ℤ ⧸ below F v) (𝓞 F ⧸ v.val)).injective
  let := Fintype.ofFinite (ℤ ⧸ below F v)
  refine ⟨Module.finrank (ℤ ⧸ below F v) (𝓞 F ⧸ v.val),Module.finrank_pos,?_⟩
  rw [cardinal,rationalNorm,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ℤ ⧸ below F v)]

section
variable [Algebra F Closure]
local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] absoluteGalois aboveFraction

local instance overIntegers : IsIntegralClosure (IntegersAbove F) ℤ Closure where
  algebraMap_injective := IsFractionRing.injective _ _
  isIntegral_iff := by
    intro x
    constructor
    · intro h
      exact ⟨⟨x,IsIntegral.tower_top (A := 𝓞 F) h⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact isIntegral_trans y.val y.property

def moveInt (σ : Galois) (x : IntegersAbove F) : IntegersAbove F :=
  galRestrict ℤ ℚ Closure (IntegersAbove F) σ x

theorem move_val (σ : Galois) (x : IntegersAbove F) :
    (moveInt F σ x).val = σ x.val := algebraMap_galRestrict_apply ℤ σ x

theorem move_mul (σ τ : Galois) (x : IntegersAbove F) :
    moveInt F (σ*τ) x = moveInt F σ (moveInt F τ x) := by
  apply Subtype.ext
  simp only [move_val,AlgEquiv.mul_apply]

theorem move_one (x : IntegersAbove F) : moveInt F 1 x = x :=
  Subtype.ext ((move_val F 1 x).trans rfl)

def residueAction (Q : Ideal (IntegersAbove F)) (g : Galois) (q : ℕ) :=
  ∀ x, Ideal.Quotient.mk Q (moveInt F g x) = (Ideal.Quotient.mk Q x)^q

theorem power_action (Q : Ideal (IntegersAbove F)) (g : Galois) (q : ℕ)
    (h : residueAction F Q g q) (f : ℕ) : residueAction F Q (g^f) (q^f) := by
  intro x
  induction f with
  | zero => simp [move_one]
  | succ n ih =>
    rw [pow_succ' g,move_mul,h,ih,← pow_mul,pow_succ]

theorem rational_at (v : Place F) (Q : Ideal (IntegersAbove F))
    [Q.IsMaximal] [Q.LiesOver v.val] :
    ∃ σ : Galois, residueAction F Q σ (rationalNorm F v) := by
  have : v.val.IsMaximal := v.property
  have : (below F v).IsMaximal := Ideal.IsMaximal.under _ _
  have : Q.LiesOver (below F v) := Ideal.LiesOver.trans Q v.val _
  let := Ideal.Quotient.algebraQuotientOfLEComap
    (show below F v ≤ Ideal.comap (algebraMap ℤ (𝓞 F)) v.val from le_rfl)
  let : Field (ℤ ⧸ below F v) := Ideal.Quotient.field _
  have : Finite (ℤ ⧸ below F v) :=
    Finite.of_injective _ (algebraMap (ℤ ⧸ below F v) (𝓞 F ⧸ v.val)).injective
  obtain ⟨σ,hσ⟩ := Frobenius.absolute ℤ ℚ Closure (IntegersAbove F) (below F v) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  exact hσ x

def inertiaAt (Q : Ideal (IntegersAbove F)) (g : Galois) :=
  ∀ x, moveInt F g x - x ∈ Q

theorem restrict_place (v : Place F) (g : Galois) (hg : IsArithmetic F v g⁻¹) :
    ∃ (Q : Ideal (IntegersAbove F)) (σ i : Galois) (f : ℕ),
      Q.IsMaximal ∧ Q.LiesOver v.val ∧ 0 < f ∧ cardinal F v = rationalNorm F v ^ f ∧
      residueAction F Q σ⁻¹ (rationalNorm F v) ∧ inertiaAt F Q i ∧ g = σ^f * i := by
  obtain ⟨_,Q,m,l,h⟩ := hg
  obtain ⟨f,hf,e⟩ := residue_degree F v
  obtain ⟨σ,a⟩ := rational_at F v Q
  have b := power_action F Q σ _ a f
  refine ⟨Q,σ⁻¹,(σ^f*g),f,m,l,hf,e,by rwa [inv_inv],?_,by rw [inv_pow,inv_mul_cancel_left]⟩
  intro x
  have hx := h (moveInt F g x)
  obtain ⟨y,hy,hmem⟩ := hx
  have eq : y = x := by
    apply Subtype.ext
    rw [hy,move_val]
    exact g.symm_apply_apply _
  rw [eq,e,← Ideal.Quotient.eq,map_pow] at hmem
  rw [← Ideal.Quotient.eq,move_mul,b,← hmem]

end
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
