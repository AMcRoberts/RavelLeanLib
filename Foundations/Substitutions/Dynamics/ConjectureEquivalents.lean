import Foundations.Substitutions.Dynamics.LinearCarrier
import Foundations.Substitutions.Dynamics.SeamReductionOwned
import Foundations.Substitutions.Dynamics.SubstGuardedGraph
import Foundations.Substitutions.Dynamics.RealPatches

/-! Statements equivalent to the Pisot conjecture in trap form, and their proofs.

Each equivalence is proved without the theorem, and the theorem then proves the statement. -/

namespace PisotSpec.ConjectureEquivalents

open Subst

theorem neverHalts_iff : NeverHalts ↔ PisotConjectureTrap := neverHalts_iff_conjecture

theorem linearCarrier_iff : LinearCarrierPrinciple ↔ PisotConjectureTrap := by
  refine ⟨pisot_of_LCP,fun h n σ β ℓ pisot lengths trap => ?_⟩
  by_cases det : σ.mat.det = 0
  · exact LinearCarrier.carrier_of_singular (zero_lt_one.trans pisot.2.1).ne' lengths det
  · exact (h n σ ⟨det,β,pisot⟩ ⟨β,ℓ,pisot,lengths,trap⟩).elim

/-- No owned trap: a set descending from a realized overlap, closed under children, without coincidences. -/
def NoOwnedTrap : Prop :=
  ∀ (n : ℕ) (σ : Subst n), σ.InvertiblePisot → ∀ (β : ℝ) (ℓ : Fin n → ℝ), IsPisotPoly σ.mat.charpoly β →
    σ.LengthVec β ℓ → ∀ T : Finset (Overlap n), σ.OwnedTrap β ℓ T →
      (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) → ¬ ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T

theorem noOwnedTrap_iff : NoOwnedTrap ↔ PisotConjectureTrap := by
  constructor
  · intro h
    refine pisotConjectureTrap_of_trapRelationOwned fun n σ hσ β ℓ pisot lengths T owned ok closed => ?_
    exact (h n σ hσ β ℓ pisot lengths T owned ok closed).elim
  · rintro h n σ hσ β ℓ pisot lengths T ⟨o,ho,real,_⟩ ok closed
    exact h n σ hσ ⟨β,ℓ,pisot,lengths,T,⟨o,ho,real⟩,ok,closed⟩

theorem trapRelationOwned_iff :
    (∀ (n : ℕ) (σ : Subst n), σ.InvertiblePisot → σ.TrapRelationOwned) ↔ PisotConjectureTrap := by
  refine ⟨pisotConjectureTrap_of_trapRelationOwned,fun h n σ hσ β ℓ pisot lengths T owned ok closed => ?_⟩
  exact (noOwnedTrap_iff.mpr h n σ hσ β ℓ pisot lengths T owned ok closed).elim

theorem noOwnedTrap : NoOwnedTrap := noOwnedTrap_iff.mpr Resolution.pisot_conjecture

theorem trapRelationOwned (n : ℕ) (σ : Subst n) (hσ : σ.InvertiblePisot) : σ.TrapRelationOwned :=
  trapRelationOwned_iff.mpr Resolution.pisot_conjecture n σ hσ

theorem seamHoldingOwned {n : ℕ} {σ : Subst n} (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) : σ.SeamHoldingOwned β ℓ :=
  fun T owned ok closed => (noOwnedTrap n σ hσ β ℓ pisot lengths T owned ok closed).elim

/-- The patch form: no closed set without coincidences contains an overlap of two legal patches that
agree on a common tile. -/
theorem no_patch_trap {n : ℕ} {σ : Subst n} (hσ : σ.InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ) (T : Finset (Overlap n))
    (ok : ∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) (closed : ∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T)
    {o : Overlap n} (ho : o ∈ T) : ¬ σ.PatchReal β ℓ o := by
  intro real
  obtain ⟨p,primitive⟩ := σ.iter_mem_of_isPrimitive (σ.invertiblePisot_isPrimitive hσ)
  exact Resolution.pisot_conjecture n σ hσ (σ.hasRealTrap_of_patchReal
    (native_image_nonempty σ β (zero_lt_one.trans pisot.2.1) ℓ lengths) primitive pisot lengths T ok closed ho real)

/-- The guarded-graph form: with realized seeds no source-owned obstruction exists. -/
theorem no_ownedTrapU {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B] (word : B → List (Fin n))
    (x : SourceChoiceCounting.Source (Fin n) B) (hσ : (SubstGraph.substOf word x).InvertiblePisot) {β : ℝ} {ℓ : Fin n → ℝ}
    (pisot : IsPisotPoly (SubstGraph.substOf word x).mat.charpoly β) (lengths : (SubstGraph.substOf word x).LengthVec β ℓ)
    (seed : Overlap n → SourceChoiceCounting.Source (Fin n) B → Prop)
    (real : ∀ o, seed o x → (SubstGraph.substOf word x).RealOverlap β ℓ o) :
    ¬ SubstGraph.OwnedTrapU word β ℓ seed x := by
  rintro ⟨T,ok,closed,v,hv,s,hs,path⟩
  have actual : ∀ w, Relation.ReflTransGen ((SubstGraph.substOf word x).IsChild β ℓ) s w →
      (SubstGraph.substOf word x).RealOverlap β ℓ w := by
    intro w path
    induction path with
    | refl => exact real s hs
    | tail _ step ih => exact realOverlap_child_realized _ β (zero_lt_one.trans pisot.2.1) ℓ lengths ih step
  exact Resolution.pisot_conjecture n _ hσ ⟨β,ℓ,pisot,lengths,T,⟨v,hv,actual v path⟩,ok,closed⟩

end PisotSpec.ConjectureEquivalents
