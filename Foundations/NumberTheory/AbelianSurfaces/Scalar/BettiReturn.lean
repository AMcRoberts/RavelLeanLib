/- Ravel Project, various models
Return to the weight-two adelic section model, dac:main.
The arithmetic complex and its comparison to the section module
remain explicit inputs. No nonzero section is an input. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSource
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Assembly

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
noncomputable section
variable {R K T J W L V Q : Type} [CommRing R] [Field K]
  [Fintype T] [Fintype J] [DecidableEq J] [Fintype W] [Fintype V] [Fintype L]
theorem return_to_global [IsDomain R] [IsNoetherianRing R]
    (C : W × W → T → R) (A : L × V → T × J → R) (q : Q → T × J → R)
    (dense : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ ArithmeticPoint φ C A q)
    (I : Ideal R) (proper : I ≠ ⊤)
    {P H : ℕ → Type} [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (H j)]
    (E : ∀ j, P j →+ (L → H j))
    (diagrams : ∀ j : ℕ, Diagram C A q (Ideal.Quotient.mk (I^(j+1))) (E (j+1)))
    {F : Type} [Field F] [NumberField F] (level : Subgroup (FinitePart F))
    (U : Submodule ℂ (sections level)) {B M N : Type} [CommRing B] [Module B U]
    [AddCommGroup M] [Module B M] [AddCommGroup N]
    (index : ℕ → Type) (edge : M →+ N)
    (down : ∀ j, P (j+1) →+ P j) (restrict : ∀ j, (L → H (j+1)) →+ (L → H j))
    (layer : ∀ j, (index j → M) →+ P (j+1))
    (adjacent : ∀ j, (index j → N) →+ (L → H (j+1)))
    (base : ∀ p : P 0, p = 0)
    (exactP : ∀ j p, down j p = 0 → ∃ x, layer j x = p)
    (injH : ∀ j, Function.Injective (adjacent j))
    (naturality : ∀ j p, E j (down j p) = restrict j (E (j+1) p))
    (graded : ∀ j x, E (j+1) (layer j x) = adjacent j (fun i => edge (x i)))
    (J₀ : Ideal B) (inc : ↥U →ₗ[B] M) (inject : Function.Injective inc)
    (support : ∀ v, edge v = 0 → ∃ u, inc u = v)
    (old : ∀ v : M, ∃ N : ℕ, ∀ b ∈ J₀^N, b • v = 0)
    {S : Type} (place : S → FinitePart F) [∀ s, Fintype (Sheets level (place s))]
    (test : S → B) (eigen : S → ℂ)
    (centered : ∀ s, test s ∈ J₀)
    (action : ∀ s (f : U), (test s • f : U).val =
      sectionHecke level (place s) f.val - eigen s • f.val) :
    ∃ f : U, adelic level f.val ≠ 0 ∧
      (∀ s, sectionHecke level (place s) f.val = eigen s • f.val) ∧
      ∃ J, realizes level f.val J := by
  obtain ⟨f,nz,hit⟩ := scalar_return (U := ↥U) (B := B) (M := M) C A q dense I proper E diagrams index edge down
    restrict layer adjacent base exactP injH naturality graded J₀ inc inject support old
  have live : f.val ≠ 0 := fun h => nz (Subtype.ext h)
  refine ⟨f,fun h => live (adelic_injective level (h.trans (map_zero _).symm)),?_,
    section_constituent level f.val live⟩
  intro s
  apply sub_eq_zero.mp
  rw [← action,hit _ (centered s)]
  rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
