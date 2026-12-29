import Mathlib

/-! Rational points of integral models over finite fields. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Classical
noncomputable section

abbrev Z := Spec (CommRingCat.of ℤ)
abbrev base (K : Type) [CommRing K] := Spec (CommRingCat.of K)

private theorem finite_affine (K : Type) [Field K] [Finite K]
    (R : CommRingCat) (π : Spec R ⟶ Z) [hπ : LocallyOfFiniteType π] :
    Finite (base K ⟶ Spec R) := by
  obtain ⟨φ,rfl : Spec.map φ = π⟩ := Spec.homEquiv.symm.surjective π
  have ft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp hπ
  have e : φ.hom = algebraMap ℤ R := Subsingleton.elim _ _
  rw [e,RingHom.finiteType_algebraMap] at ft
  obtain ⟨s,hs⟩ := ft.out
  let eval (f : R →+* K) : ↥s → K := fun x => f x.val
  have inj : Function.Injective eval := by
    intro f g h
    let alg (a : R →+* K) : R →ₐ[ℤ] K :=
      { a with commutes' := fun z => by simp }
    have eq : alg f = alg g :=
      AlgHom.ext_of_adjoin_eq_top hs (fun x hx => congrFun h ⟨x,hx⟩)
    exact congrArg AlgHom.toRingHom eq
  let : Finite (R →+* K) := Finite.of_injective eval inj
  let read (f : base K ⟶ Spec R) : R →+* K := (Spec.preimage f).hom
  apply Finite.of_injective read
  intro f g h
  have eq : Spec.preimage f = Spec.preimage g := CommRingCat.hom_ext h
  exact (Spec.map_preimage f).symm.trans ((congrArg Spec.map eq).trans (Spec.map_preimage g))

theorem finite_points (K : Type) [Field K] [Finite K] {X : Scheme}
    (π : X ⟶ Z) [LocallyOfFiniteType π] [CompactSpace X] : Finite (base K ⟶ X) := by
  let U : X.OpenCover := X.affineCover.finiteSubcover
  have each (i : U.I₀) : Finite (base K ⟶ U.X i) := by
    let e := (U.X i).isoSpec
    have := finite_affine K _ (e.inv ≫ U.f i ≫ π)
    exact Finite.of_injective (fun f : base K ⟶ U.X i => f ≫ e.hom)
      (fun _ _ h => (cancel_mono e.hom).mp h)
  let combine (z : Σ i : U.I₀, base K ⟶ U.X i) := z.2 ≫ U.f z.1
  apply Finite.of_surjective combine
  intro f
  let i := U.idx (f (IsLocalRing.closedPoint K))
  have cover : Set.range f ⊆ (U.f i).opensRange := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map f.continuous).mem_open
      (U.f i).opensRange.2 (U.covers _)
  exact ⟨⟨i,IsOpenImmersion.lift (U.f i) f cover⟩,IsOpenImmersion.lift_fac _ _ _⟩

/-- The generic fibre is identified with the specified rational variety.
The section supplies a point in every fibre. -/
structure Model (A : Over (base ℚ)) where
  X : Scheme
  π : X ⟶ Z
  finiteType : LocallyOfFiniteType π
  compact : CompactSpace X
  origin : Z ⟶ X
  section_eq : origin ≫ π = 𝟙 Z
  generic : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))).obj
    (Over.mk π) ≅ A

variable {A : Over (base ℚ)} (M : Model A)
def count (K : Type) [Field K] := Nat.card (base K ⟶ M.X)

theorem count_pos (K : Type) [Field K] [Finite K] : 0 < count M K := by
  let : LocallyOfFiniteType M.π := M.finiteType
  let : CompactSpace M.X := M.compact
  let : Finite (base K ⟶ M.X) := finite_points K M.π
  let : Nonempty (base K ⟶ M.X) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ℤ K)) ≫ M.origin⟩
  exact Nat.card_pos

#print axioms finite_points
#print axioms count_pos
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
