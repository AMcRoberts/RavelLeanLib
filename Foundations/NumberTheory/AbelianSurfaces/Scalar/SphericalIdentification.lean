/- Ravel Project, various models
Modularity of abelian surfaces over Q, arithmetic-to-linear part
of dmt:identify. The cover and the sample readings are explicit
inputs. The local comparison and both induced maps are conclusions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTransport
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {R K G S J : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [Field K] [DecidableEq K] [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    [Group G] [Fintype J]

abbrev specializeAction (φ : R →+* K) (ρ : G →* Sq R 4) : G →* Sq K 4 :=
  φ.mapMatrix.toMonoidHom.comp ρ

theorem spherical_identification
    (D : Ideal R) (proper : D ≠ ⊤) (φ : R →+* K)
    (ρ σ : G →* Sq R 4) (a : Fin 16 → G) (u : J → G)
    (Q : ℕ → Type) [∀ k, Group (Q k)] [∀ k, DecidableEq (Q k)]
    (q : ∀ k, G →* Q k)
    (A B : ∀ k, Q k →* Sq (R ⧸ D^k) 4)
    (left : ∀ k g, A k (q k g) = (ρ g).map (Ideal.Quotient.mk (D^k)))
    (right : ∀ k g, B k (q k g) = (σ g).map (Ideal.Quotient.mk (D^k)))
    (f : ∀ k, S → Q k) (ws : ∀ k, List (Witness S (Q k)))
    (same : ∀ k, ∀ w ∈ ws k, (A k (f k w.1)).charpoly = (B k (f k w.1)).charpoly)
    (cover : ∀ k, (table (f k) (ws k) (q k ∘ testWord a u)).isSome = true)
    (good : (gram (specializeAction φ ρ ∘ a)).det ≠ 0)
    (L T : Sq K 4) (s : IsUnit L) (t : IsUnit T) (μ : Fin 16 → K)
    (sa : ∀ x, x ⬝ᵥ L *ᵥ x = 0) (ta : ∀ x, x ⬝ᵥ T *ᵥ x = 0)
    (mult₁ : ∀ i, (specializeAction φ ρ (a i))ᵀ * L * specializeAction φ ρ (a i) = μ i • L)
    (mult₂ : ∀ i, (specializeAction φ σ (a i))ᵀ * T * specializeAction φ σ (a i) = μ i • T)
    {Λ : Type} {H : Λ → Type} [∀ l, Group (H l)] [∀ l, TopologicalSpace (H l)]
    (ι : ∀ l, H l →* G) (cr : ∀ l, Continuous ((specializeAction φ ρ).comp (ι l)))
    (cs : ∀ l, Continuous ((specializeAction φ σ).comp (ι l)))
    (dense : ∀ l, Dense (Subgroup.closure {g : H l | ι l g ∈ Set.range u} : Set (H l))) :
    ∃ (P : (Sq K 4)ˣ) (c : K),
      solveFrame (specializeAction φ ρ ∘ a) (specializeAction φ σ ∘ a) = some P.val ∧
      c ≠ 0 ∧ P.valᵀ*T*P.val = c • L ∧
      (∀ l g, specializeAction φ σ (ι l g) * P.val = P.val * specializeAction φ ρ (ι l g)) ∧
      (∀ U : Submodule K (Fin 4 → K), U ≤ perpSpace L U →
        moved P U ≤ perpSpace T (moved P U) ∧
        Nonempty (middle L U ≃ₗ[K] middle T (moved P U))) ∧
      ∃ e : LinearMap.ker (contraction L sa) ≃ₗ[K] LinearMap.ker (contraction T ta),
        ∀ z, (e z).val = exteriorFrame P z.val := by
  have tr := jet_tests D proper ρ σ a u Q q A B left right f ws same cover
  have eq := tests_map φ ρ σ a u tr
  obtain ⟨P,c,h,nz,form,acts⟩ := solve_places (specializeAction φ ρ)
    (specializeAction φ σ) a u rfl good eq L T s t μ mult₁ mult₂ ι cr cs dense
  exact ⟨P,c,h,nz,form,acts,fun U iso =>
    ⟨move_isotropic P L T nz form U iso,⟨middleMap P L T nz form U⟩⟩,
    primitiveFrame P L T nz form sa ta,fun _ => rfl⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
