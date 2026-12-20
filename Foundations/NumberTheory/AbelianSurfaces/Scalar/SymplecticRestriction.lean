/- Ravel Project, various models
Restriction along the standard inclusion is contravariant. It maps
Betti classes and commutes with translations coming from GSp4. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizedTranslation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField Simplicial AlgebraicTopology
open scoped CategoryTheory.MonObj Classical NumberField.AdeleRing
noncomputable section

theorem compact_to_simOrthogonal {R : Type} [CommRing R]
    (k : GSp R) (h : k ∈ compactModCenter R) : standard R k ∈ simOrthogonal R := by
  refine ⟨multiplier R k,?_⟩
  let J := Matrix.J (Fin 2) R
  let M := (standard R k).val
  have c : M * J = J * M := h
  have l : Mᵀ * J * M = (multiplier R k).val • J := k.property
  have e : Mᵀ * M * J = (multiplier R k).val • J := by
    rw [Matrix.mul_assoc,c,← Matrix.mul_assoc,l]
  have j : J * J = -1 := J_squared _ _
  have a := congrArg (fun B => B * J) e
  change Mᵀ * M * J * J = ((multiplier R k).val • J) * J at a
  rw [Matrix.mul_assoc,j,Matrix.smul_mul,j,Matrix.mul_neg,Matrix.mul_one,smul_neg,neg_inj] at a
  exact a

abbrev forgetFinite := standard 𝔸ᶠ[ℚ]
abbrev forgetRat := standard ℚ
abbrev forgetArch := standard (InfiniteAdeleRing ℚ)

def forgetSpace : C(Domain ℚ,Space) where
  toFun := Quotient.map' forgetArch (by
    intro x y e
    rw [QuotientGroup.leftRel_eq] at e ⊢
    dsimp only
    rw [← map_inv,← map_mul]
    exact compact_to_simOrthogonal _ e)
  continuous_toFun := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    have c : Continuous forgetArch := by
      change Continuous (fun g : Arch ℚ => g.val.1)
      exact continuous_subtype_val.fst
    exact QuotientGroup.continuous_mk.comp c

theorem forget_action (rat : Rational ℚ) (z : Domain ℚ) :
    forgetSpace (archMap ℚ rat • z) = archGL (forgetRat rat) • forgetSpace z := by
  induction z using QuotientGroup.induction_on with
  | _ a =>
    change (QuotientGroup.mk (forgetArch (archMap ℚ rat * a)) : Space) =
      QuotientGroup.mk (archGL (forgetRat rat) * forgetArch a)
    rw [map_mul]; rfl

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : RatGL →* Module.End ℂ V) (K : Subgroup FiniteGL)

def restrictCochain (n : SimplexCategory) :
    cochains archGL finiteGL τ K Space n →ₗ[ℂ]
    cochains (archMap ℚ) (finiteMap ℚ) (τ.comp forgetRat) (K.comap forgetFinite) (Domain ℚ) n where
  toFun x := ⟨fun s y => x.val (forgetSpace.comp s) (forgetFinite y),by
    constructor
    · intro rat s y
      have eq : forgetSpace.comp (archMap ℚ rat • s) = archGL (forgetRat rat) • forgetSpace.comp s := by
        apply ContinuousMap.ext; intro a; exact forget_action rat (s a)
      dsimp only
      rw [eq,map_mul]
      exact x.property.1 (forgetRat rat) (forgetSpace.comp s) (forgetFinite y)
    · intro s y k hk
      dsimp only
      rw [map_mul]
      exact x.property.2 _ _ _ hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictFaces : geometric archGL finiteGL τ K Space ⟶
    geometric (archMap ℚ) (finiteMap ℚ) (τ.comp forgetRat) (K.comap forgetFinite) (Domain ℚ) where
  app n := ModuleCat.ofHom (restrictCochain τ K n)
  naturality _ _ _ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro; rfl

def restrictComplex : complex archGL finiteGL τ K Space ⟶
    arithmeticComplex ℚ (τ.comp forgetRat) (K.comap forgetFinite) :=
  AlternatingCofaceMapComplex.map (restrictFaces τ K)

def restrictMiddle :
    cohomology archGL finiteGL τ K Space (3 * Module.finrank ℚ ℚ) ⟶
    middleBetti ℚ (τ.comp forgetRat) (K.comap forgetFinite) :=
  HomologicalComplex.homologyMap (restrictComplex τ K) _

theorem restrict_level_open (h : IsOpen (K : Set FiniteGL)) :
    IsOpen (K.comap forgetFinite : Set (FinitePart ℚ)) :=
  h.preimage (show Continuous forgetFinite from continuous_subtype_val.fst)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F)) (v : Away F p bad)
    (law : (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      localMatrix A b (placesFrob F p bad) v = (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])

include law in
theorem frob_restriction (n : SimplexCategory) (x : cochains archGL finiteGL τ ⊥ Space n)
    (s : Cell (Domain ℚ) n) (y : FinitePart ℚ) :
    (restrictCochain τ ⊥ n (shift archGL finiteGL τ Space n (act A b (placesFrob F p bad v)) x)).val s y =
    (restrictCochain τ ⊥ n x).val s (y * frobDeck A b bad v law) := by
  change x.val _ (forgetFinite y * _) = x.val _ (forgetFinite (y * frobDeck A b bad v law))
  rw [map_mul]; rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
