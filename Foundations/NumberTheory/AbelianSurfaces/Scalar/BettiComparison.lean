/- Ravel Project, various models
The common spherical coefficient of a Betti class and a weight-two
section. The equality is on every tested double coset and uses the
actual number of sheets, without a measure convention at the place. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSpherical

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Simplicial
noncomputable section
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module ℂ V]

def finiteRight (F : Type) [Field F] [NumberField F] :
    FinitePart F →* Module.End ℂ (Global F → ℂ) :=
  (rightRegular (Global F)).comp (MonoidHom.inr (Arch F) (FinitePart F))

variable (K : Subgroup (FinitePart F))
theorem section_fixed (f : sections K) : adelic K f ∈ fixed (finiteRight F) K :=
  fun k hk => funext fun g => (adelic_laws K f).2.1 g k hk

def smoothSection (op : IsOpen (K : Set (FinitePart F))) (f : sections K) :
    smooth (finiteRight F) := ⟨adelic K f,K,op,section_fixed K f⟩

theorem smoothSection_eigen (op : IsOpen (K : Set (FinitePart F))) (f : sections K)
    (t : FinitePart F) [Fintype (Sheets K t)] {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (c : ℂ) (hit : sectionHecke K t f = c • f) :
    (∑ i, smoothAction (finiteRight F) ((rep i).val*t) (smoothSection K op f)) =
      c • smoothSection K op f := by
  apply Subtype.ext
  rw [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact (section_translation K t rep full f).symm.trans (by rw [hit,map_smul]; rfl)

abbrev BettiTower (τ : Rational F →* Module.End ℂ V) (n : ℕ) :=
  Tower (archMap F) (finiteMap F) τ (Domain F) n

set_option maxHeartbeats 850000 in
theorem common_spherical
    (op : IsOpen (K : Set (FinitePart F))) (compact : IsCompact (K : Set (FinitePart F)))
    (τ : Rational F →* Module.End ℂ V) (n : ℕ)
    (x : cochains (archMap F) (finiteMap F) τ K (Domain F) ⦋n+1⦌)
    (hx : differential (archMap F) (finiteMap F) τ (Domain F) K (n+1) x = 0)
    (nx : ¬ ∃ y, differential (archMap F) (finiteMap F) τ (Domain F) K n y = x)
    (f : sections K) (nf : f ≠ 0) :
    let z := realize (archMap F) (finiteMap F) τ (Domain F) K op n x hx
    let v := smoothSection K op f
    ∃ (P : BettiTower τ n →ₗ[ℂ] FinitePart F → ℂ)
      (Q : smooth (finiteRight F) →ₗ[ℂ] FinitePart F → ℂ),
      P z 1 = 1 ∧ Q v 1 = 1 ∧
      (∀ b u, P (towerAction (archMap F) (finiteMap F) τ (Domain F) n b u) =
        rightRegular _ b (P u)) ∧
      (∀ b u, Q (smoothAction (finiteRight F) b u) = rightRegular _ b (Q u)) ∧
      ∀ (t : FinitePart F) [Fintype (Sheets K t)] {I : Type} [Fintype I] [Nonempty I]
        (rep : I → K), Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)) →
        ∀ c : ℂ, (∃ y, differential (archMap F) (finiteMap F) τ (Domain F) K n y =
          onCochains K t (archMap F) (finiteMap F) τ (Domain F) _ x - c • x) →
        sectionHecke K t f = c • f →
        P z t = Q v t ∧ P z t = c / Fintype.card I := by
  intro z v
  have live : z ≠ 0 := fun h => nx ((realize_zero _ _ _ _ K op compact n x hx).mp h)
  have nv : v ≠ 0 := by
    intro h
    apply nf
    apply adelic_injective K
    rw [map_zero]
    exact congrArg (fun y : smooth (finiteRight F) => y.val) h
  have fv : v ∈ fixed (smoothAction (finiteRight F)) K :=
    fun k hk => Subtype.ext (section_fixed K f k hk)
  obtain ⟨P,Q,hp,hq,ip,iq,matchAt⟩ := match_functions
    (towerAction (archMap F) (finiteMap F) τ (Domain F) n) K
    (smoothAction (finiteRight F)) compact (tower_smooth _ _ _ _ _)
    (smoothAction_all _) z v live nv (realize_fixed _ _ _ _ K op n x hx) fv
  refine ⟨P,Q,hp,hq,ip,iq,?_⟩
  intro t _ I _ _ rep full c cycle eig
  obtain ⟨y,hy⟩ := cycle
  exact matchAt t rep c (realize_hecke _ _ _ _ K op n x hx t rep full c y hy)
    (smoothSection_eigen K op f t rep full c eig)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
