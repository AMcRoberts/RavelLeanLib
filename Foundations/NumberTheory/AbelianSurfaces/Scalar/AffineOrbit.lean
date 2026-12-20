/- Ravel Project, various models
The invariant affine scheme and the topological quotient on each
simultaneous translation chart. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FourfoldChart
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj Pointwise
noncomputable section

section
variable (G B : Type) [Group G] [Finite G] [CommRing B] [MulSemiringAction G B]
local instance fixedExtension : Algebra.IsInvariant (FixedPoints.subring B G) B G where
  isInvariant x hx := ⟨⟨x,hx⟩,rfl⟩

theorem quotient_spectrum :
    let S := FixedPoints.subring B G
    let q := PrimeSpectrum.comap (algebraMap S B)
    Algebra.IsIntegral S B ∧ Topology.IsQuotientMap q ∧
      ∀ x y : PrimeSpectrum B, q x = q y → ∃ g : G, y.asIdeal = g • x.asIdeal := by
  intro S q
  have integral : Algebra.IsIntegral S B := Algebra.IsInvariant.isIntegral S B G
  have faith : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr
    Subtype.val_injective
  have sur : Function.Surjective q := Algebra.IsIntegral.comap_surjective S B
  have cl : IsClosedMap q := PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (show (algebraMap S B).IsIntegral from integral.1)
  refine ⟨integral,cl.isQuotientMap (PrimeSpectrum.continuous_comap _) sur,?_⟩
  intro x y e
  exact Algebra.IsInvariant.exists_smul_of_under_eq S B G _ _ (congrArg PrimeSpectrum.asIdeal e)
end

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))
  (H : Subgroup Galois) (n : ℕ)
  {V : Index → (baseExt A).Opens} (h : fixedPatches (p := p) A n V)

abbrev deckGroup := Multiplicative (orbitKernel A b H n)
abbrev chartSpace (W : Index → (baseExt A).Opens) := (fourProduct (fun i => patch A (W i))).left
abbrev chartRing (W : Index → (baseExt A).Opens) := Γ(chartSpace A W, ⊤)

def deckPull (g : deckGroup A b H n) : chartRing A V →+* chartRing A V :=
  (onFour A b H n h g.toAdd).left.appTop.hom

@[instance_reducible] def deckAction : MulSemiringAction (deckGroup A b H n) (chartRing A V) where
  smul g x := deckPull A b H n h g x
  smul_zero g := map_zero _
  smul_one g := map_one _
  smul_add g x y := map_add _ x y
  smul_mul g x y := map_mul _ x y
  one_smul x := by
    change (onFour A b H n h 0).left.appTop.hom x = x
    rw [onFour_zero]; rfl
  mul_smul g k x := by
    change (onFour A b H n h (g.toAdd + k.toAdd)).left.appTop.hom x = deckPull A b H n h g (deckPull A b H n h k x)
    rw [← onFour_add,Over.comp_left,Scheme.Hom.comp_appTop]
    rfl

def chartInvariants : Subring (chartRing A V) :=
  letI := deckAction A b H n h
  FixedPoints.subring (chartRing A V) (deckGroup A b H n)

def localQuotient : Scheme := Spec (.of (chartInvariants A b H n h))

def chartProjection : chartSpace A V ⟶ localQuotient A b H n h :=
  (chartSpace A V).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartInvariants A b H n h).subtype)

theorem local_spectrum :
    letI := deckAction A b H n h
    let S := chartInvariants A b H n h
    let q := PrimeSpectrum.comap (algebraMap S (chartRing A V))
    Algebra.IsIntegral S (chartRing A V) ∧ Topology.IsQuotientMap q ∧
      ∀ x y : PrimeSpectrum (chartRing A V), q x = q y →
        ∃ g : deckGroup A b H n, y.asIdeal = g • x.asIdeal := by
  let := deckAction A b H n h
  have : Finite (orbitKernel A b H n) := kernel_finite A b H n
  exact quotient_spectrum (deckGroup A b H n) (chartRing A V)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
