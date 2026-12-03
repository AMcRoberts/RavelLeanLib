import Mathlib
import Foundations.NaturalExtensionDynamics
import Foundations.ErgodicWindowCoincidence
open Foundations
open Foundations.CoincidenceTheorem
namespace Foundations.Substitutions.Dynamics.CoincidenceWindows

/-!
## Source map

This is the finite-window counting kernel corresponding to BBK (4.4): finite
coordinate windows separate finite families of inverse-limit histories, so
finite-window fibre bounds are equivalent to the genuine fibre bound.
-/
namespace CoincidenceTheorem
namespace NaturalExtensionWindows

universe u

/-- The first `N+1` coordinates of an inverse-limit history. -/
def coordWindow {X : Type u} {f : X → X} (N : ℕ)
    (x : NaturalExtension f) : Fin (N + 1) → X :=
  fun i => x.coord i.1

/-- A chosen coordinate which separates two distinct histories.  Equal
histories are assigned depth zero only to make the function total. -/
noncomputable def separationDepth {X : Type u} {f : X → X}
    (x z : NaturalExtension f) : ℕ := by
  classical
  exact if h : x = z then 0
    else Classical.choose (NaturalExtension.exists_coord_ne_of_ne h)

/-- The chosen separation depth really separates distinct histories. -/
theorem coord_ne_at_separationDepth
    {X : Type u} {f : X → X}
    {x z : NaturalExtension f} (h : x ≠ z) :
    x.coord (separationDepth x z) ≠ z.coord (separationDepth x z) := by
  rw [separationDepth, dif_neg h]
  exact Classical.choose_spec (NaturalExtension.exists_coord_ne_of_ne h)

/-- Every finite collection of inverse-limit histories is simultaneously
separated by one sufficiently deep initial coordinate window. -/
theorem exists_common_separation_depth
    {X : Type u} {f : X → X} (s : Finset (NaturalExtension f)) :
    ∃ N : ℕ, Set.InjOn (coordWindow N) (↑s : Set (NaturalExtension f)) := by
  classical
  let N : ℕ := (s.product s).sup
    (fun p => separationDepth p.1 p.2)
  refine ⟨N, ?_⟩
  intro x hx z hz hwin
  by_contra hne
  have hp : (x, z) ∈ s.product s := Finset.mem_product.mpr ⟨hx, hz⟩
  have hle : separationDepth x z ≤ N := by
    exact Finset.le_sup (s := s.product s)
      (f := fun p => separationDepth p.1 p.2) hp
  have hcoord :
      x.coord (separationDepth x z) = z.coord (separationDepth x z) := by
    have := congrFun hwin
      (⟨separationDepth x z, Nat.lt_succ_of_le hle⟩ : Fin (N + 1))
    exact this
  exact (coord_ne_at_separationDepth hne) hcoord

/-- The canonical finite-window system on a natural extension. -/
noncomputable def finiteWindowSystem {X : Type u} (f : X → X) :
    FiniteWindowSystem (NaturalExtension f) where
  Window N := Fin (N + 1) → X
  observe N := coordWindow N
  separatesFinite := exists_common_separation_depth

/-- BBK (4.4) specialized to actual inverse-limit coordinate windows. -/
theorem fiberCardLE_iff_all_coordWindowCardLE
    {X : Type u} {Y : Type*} {f : X → X}
    {h : NaturalExtension f → Y} {y : Y} {c : ℕ} :
    FiberCardLE h y c ↔
      ∀ N : ℕ, WindowCardLE (finiteWindowSystem f) h N c y := by
  exact fiberCardLE_iff_all_windowCardLE (finiteWindowSystem f)

end NaturalExtensionWindows
end CoincidenceTheorem

end Foundations.Substitutions.Dynamics.CoincidenceWindows
