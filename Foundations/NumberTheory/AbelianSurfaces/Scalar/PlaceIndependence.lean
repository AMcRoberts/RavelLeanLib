/- Ravel Project, various models
Independence of both the prime above the chosen place and the power
map lift, for actions trivial on the corresponding inertia. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FrobeniusIndependence
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceFrobenius

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open NumberField
noncomputable section
variable (F : Type) [Field F] [NumberField F] [Algebra F Closure]
local instance : Algebra (𝓞 F) Closure :=
  ((algebraMap F Closure).comp (algebraMap (𝓞 F) F)).toAlgebra
local instance : IsScalarTower (𝓞 F) F Closure :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] galoisAbove aboveFraction

def overBase : Gal(Closure/F) →* Galois where
  toFun σ := σ.restrictScalars ℚ
  map_one' := rfl
  map_mul' _ _ := rfl

local instance integersAction : MulSemiringAction Gal(Closure/F) (IntegersAbove F) :=
  IsIntegralClosure.MulSemiringAction (𝓞 F) F Closure (IntegersAbove F)

local instance integersComm : SMulCommClass Gal(Closure/F) (𝓞 F) (IntegersAbove F) :=
  ⟨fun g a b => map_smul (galRestrict (𝓞 F) F Closure (IntegersAbove F) g) a b⟩

theorem represent_lift (v : Place F) (g : Galois) (hg : IsArithmetic F v g) :
    ∃ (σ : Gal(Closure/F)) (Q : Ideal (IntegersAbove F)),
      overBase F σ = g ∧ Q.IsMaximal ∧ Q.LiesOver v.val ∧ IsArithFrobAt (𝓞 F) σ Q := by
  obtain ⟨fix,Q,m,l,h⟩ := hg
  let σ : Gal(Closure/F) := {g.toRingEquiv with commutes' := fix}
  refine ⟨σ,Q,rfl,m,l,?_⟩
  intro x
  obtain ⟨y,hy,he⟩ := h x
  change galRestrict (𝓞 F) F Closure (IntegersAbove F) σ x -
    x ^ Nat.card (𝓞 F ⧸ Q.under (𝓞 F)) ∈ Q
  have e : galRestrict (𝓞 F) F Closure (IntegersAbove F) σ x = y :=
    Subtype.ext ((algebraMap_galRestrict_apply (𝓞 F) σ x).trans hy.symm)
  rw [e,← Ideal.over_def Q v.val]
  exact he

variable {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]

def Unramified (v : Place F) (ρ : Galois →* Matrix I I K) : Prop :=
  ∀ Q : Ideal (IntegersAbove F), Q.IsMaximal → Q.LiesOver v.val →
    ∀ i ∈ Q.inertia Gal(Closure/F), ρ (overBase F i) = 1

theorem unramified_polynomial (v : Place F) (ρ : Galois →* Matrix I I K)
    (ur : Unramified F v ρ) (g h : Galois)
    (hg : IsArithmetic F v g⁻¹) (hh : IsArithmetic F v h⁻¹) :
    (ρ g).charpoly = (ρ h).charpoly := by
  obtain ⟨a,P,ep,mp,lp,hp⟩ := represent_lift F v _ hg
  obtain ⟨b,Q,eq,mq,lq,hq⟩ := represent_lift F v _ hh
  let : TopologicalSpace (IntegersAbove F) := ⊥
  have : DiscreteTopology (IntegersAbove F) := ⟨rfl⟩
  have : ContinuousSMul Gal(Closure/F) (IntegersAbove F) := by
    refine (continuousSMul_iff_stabilizer_isOpen (M := Gal(Closure/F)) (X := IntegersAbove F)).mpr ?_
    intro x
    have e : MulAction.stabilizer Gal(Closure/F) x =
        MulAction.stabilizer Gal(Closure/F) x.val := by
      ext t
      change galRestrict (𝓞 F) F Closure (IntegersAbove F) t x = x ↔ t x.val = x.val
      rw [← (FaithfulSMul.algebraMap_injective (IntegersAbove F) Closure).eq_iff,algebraMap_galRestrict_apply]
      rfl
    rw [e]
    exact stabilizer_isOpen_of_isIntegral _
  have : Algebra.IsInvariant (𝓞 F) (IntegersAbove F) Gal(Closure/F) :=
    Frobenius.fixed_integral (𝓞 F) F Closure (IntegersAbove F)
  have e := Frobenius.same_charpoly v.val P Q a b hp hq
    (ρ.comp (overBase F)) (ur Q mq lq)
  simpa only [MonoidHom.comp_apply,map_inv,ep,eq,inv_inv] using e
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
