import Foundations.Substitutions.Dynamics.ATGMain

/-! # The substitution side of the Wilson reduction, exactly

For every substitution with a length vector: either the physical tiling space is empty, or it
carries an invariant probability measure for the translation flow, its transfer packets are either
regular (positive definite neutral Hamiltonian, every coordinate reaches coincidence, positive
ground energy) or singular (a trap packet with an exact zero mode and full width at every level),
and every exchange of two words with equal letter counts is read exactly: below every placed tile
some descendant window is read identically by the two refined words, or the exchange is singular,
with at least two sheets, each a legal tiling. There is no Pisot, determinant, primitivity or trap
hypothesis, and no error term. -/

namespace Foundations.Substitutions.WilsonTick.ExactWilson

open PisotSpec PisotSpec.Subst PisotSpec.ATGConclusions PisotSpec.SingularTiling
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory

theorem wilson_exact_main {n : ℕ} (σ : Subst n) {β : ℝ} {ℓ : Fin n → ℝ} (len : σ.LengthVec β ℓ) :
    ((n = 0 ∨ β ≤ 1) ∧ IsEmpty (PhysicalTiling σ.img ℓ)) ∨
    (∃ ex : 1 < β,
      (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
      (RegularPackets len ex ∨ SingularPacket len ex) ∧
      ¬ (RegularPackets len ex ∧ SingularPacket len ex) ∧
      ∀ u v : List (Fin n), ab u = ab v → ∀ D : Fin n → ℤ, ExactExchange σ β ℓ u v D) := by
  rcases tiling_cases len with e | ⟨ex, μ, _, pk, nb⟩
  · exact Or.inl e
  · refine Or.inr ⟨ex, μ, pk, nb, fun u v bal D => ?_⟩
    rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨a⟩⟩
    · exact Or.inl fun _ Q => isEmptyElim Q.1
    · exact exchange_reads len ex a bal D

end Foundations.Substitutions.WilsonTick.ExactWilson

#print axioms Foundations.Substitutions.WilsonTick.ExactWilson.wilson_exact_main
