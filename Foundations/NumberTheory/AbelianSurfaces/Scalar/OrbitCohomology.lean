/- Ravel Project, various models
A nonzero geometric orbit reading in H⁰, its restriction to the
symplectic variety, and a simultaneous return in all positive degrees.
The component character is recorded throughout. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ZeroNaturality
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MarkedReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField
open scoped CategoryTheory.MonObj Classical
noncomputable section
local instance orbitDec (A : Variety) [GrpObj A] : DecidableEq (Index → Points A) := Classical.typeDecidableEq _

abbrev ZeroGL (K : Subgroup FiniteGL) := cohomology archGL finiteGL (scalarCoeff RatGL) K Space 0

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    (χ : FiniteGL →* ℂ)

def coeffAction : Galois →* Module.End ℂ ℂ where
  toFun g := LinearMap.mulLeft ℂ (χ (act A b g))
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

def characterMarks (n : ℕ) (triv : trivialAt A b χ n) :
    marks A b (coeffAction A b χ) n :=
  (identify A b (coeffAction A b χ) n).symm ⟨1,fun g hg => by
    change χ (act A b g) * 1 = 1
    rw [triv g hg,mul_one]⟩

theorem character_base (n : ℕ) (triv : trivialAt A b χ n) :
    (base A b _ n (characterMarks A b χ n triv)).val = 1 :=
  congrArg Subtype.val ((identify A b (coeffAction A b χ) n).apply_symm_apply _)

theorem character_read (n : ℕ) (triv : trivialAt A b χ n) (g : Galois) :
    (characterMarks A b χ n triv).val (mark A b n g) = χ (act A b g) := by
  rw [from_base,character_base]
  exact mul_one _

variable (K : Subgroup FiniteGL) (rat : ∀ g, χ (finiteGL g) = 1) (tr : ∀ k ∈ K, χ k = 1)

def realizeOrbit (rat : ∀ g, χ (finiteGL g) = 1) (tr : ∀ k ∈ K, χ k = 1)
    (n : ℕ) (triv : trivialAt A b χ n) :
    (Stage A b n → ℂ) →ₗ[ℂ] ZeroGL K :=
  (send A b (coeffAction A b χ) n (characterMarks A b χ n triv)).smulRight (line K χ rat tr)

theorem realize_mark (n : ℕ) (triv : trivialAt A b χ n) (g : Galois) :
    realizeOrbit A b χ K rat tr n triv (Pi.single (mark A b n g) 1) =
      χ (act A b g) • line K χ rat tr := by
  unfold realizeOrbit
  rw [LinearMap.smulRight_apply,send_point,character_read]

theorem realize_pair (n : ℕ) (triv : trivialAt A b χ (n+1)) (h : Galois)
    (ne : χ (act A b h) ≠ 1) :
    realizeOrbit A b χ K rat tr (n+1) triv (pairVector A b n h (χ (act A b h))) =
      line K χ rat tr := by
  have e := pair_read A b (coeffAction A b χ) n h _ ne (characterMarks A b χ _ triv)
    (show χ (act A b h) * _ = _ from rfl)
  rw [character_base] at e
  unfold realizeOrbit
  rw [LinearMap.smulRight_apply,e,one_smul]

theorem orbit_hecke (n : ℕ) (triv : trivialAt A b χ n) (g : Galois)
    [Fintype (Sheets K (act A b g))] (y : Stage A b n → ℂ) :
    (onBetti K (act A b g) archGL finiteGL (scalarCoeff RatGL) Space 0).hom
      (realizeOrbit A b χ K rat tr n triv y) =
    (Fintype.card (Sheets K (act A b g)) : ℂ) •
      realizeOrbit A b χ K rat tr n triv ((stageAction A b n g)⁻¹.permMatrix ℂ *ᵥ y) := by
  unfold realizeOrbit
  rw [LinearMap.smulRight_apply,LinearMap.smulRight_apply,send_action,map_smul]
  have e := hecke_component archGL finiteGL Space K χ rat tr (act A b g)
  unfold line
  rw [e,← mul_smul,← mul_smul]
  congr 1
  change _ = _ * (χ (act A b g) * _)
  ring

variable {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F)) (v : Away F p bad)
    (polar : (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      localMatrix A b (placesFrob F p bad) v = (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])

set_option maxHeartbeats 1200000 in
include polar in
theorem orbit_betti (N : ℕ) :
    ∃ (ξ : FiniteGL →* ℂ) (L : Subgroup FiniteGL) (_ : IsOpen (L : Set FiniteGL))
      (r : ∀ a, ξ (finiteGL a) = 1) (k : ∀ t ∈ L, ξ t = 1),
      (∀ t, ‖ξ t‖ = 1) ∧ ∃ (n : ℕ) (_ : N ≤ n) (triv : trivialAt A b ξ (n+1))
      (y : Stage A b (n+1) → ℂ),
        projOp A b n ℂ *ᵥ y = 0 ∧ H A b n *ᵥ y = 0 ∧
        (restrictionZero L).hom (realizeOrbit A b ξ L r k (n+1) triv y) ≠ 0 ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (τ : RatGL →* Module.End ℂ V) (d : ℕ),
          SplitStage A b (rightAction τ d) ξ N n y := by
  obtain ⟨ξ,L,op,r,k,norm,n,le,triv,h,fix,ne⟩ := detector_above A b bad v polar N
  refine ⟨ξ,L,op,r,k,norm,n,le,triv,pairVector A b n h (ξ (act A b h)),
    pair_closed A b n h _ fix,pair_new A b n h _ fix,?_,?_⟩
  · rw [realize_pair A b ξ L r k n triv h ne]
    exact line_restrict_live L ξ r k
  · intro V _ _ τ d
    exact betti_split A b ξ L op r k N n le triv h fix ne τ d
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
