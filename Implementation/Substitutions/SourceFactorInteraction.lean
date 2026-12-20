import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.Substitutions.ComponentActions.DrivenFactorInteraction

/-!
# Driven factor interaction on literal source histories

The coupled coordinates reconstruct the ORIGINAL count payload of the same
`SeedWitness.extendAlong?` execution. The input is the actual indexed prefix
difference, and the global same-label return remains inside the witness.

A pair of alignments with identical resulting geometric states but different
original prefix increments supplies actual original history memory. The
existence of such an alignment collision is not inferred from NC here.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.Substitutions.ComponentActions.DrivenFactorInteraction
open Foundations.WordSubstitution

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SourcePairReturn

theorem coupled_coordinates_extend (p : SourceData) {d r : ℕ}
    (R : Matrix (Fin p.N) (Fin d) ℤ) (H : Matrix (Fin p.N) (Fin r) ℤ)
    (B : Matrix (Fin d) (Fin d) ℤ) (C : Matrix (Fin r) (Fin r) ℤ)
    (E : Matrix (Fin r) (Fin d) ℤ)
    (coupling : incidenceMatrixInt p.sigma * R = R * B + H * E)
    (history : incidenceMatrixInt p.sigma * H = H * C)
    (s : SeedWitness p) (ij : pE p × pE p) (parents : Parents s.state ij)
    (z input : (Fin d → ℤ) × (Fin r → ℤ))
    (initial : encode R H z = s.originalDefect)
    (prefix : encode R H input = sourceIncomingParikhIncrement p ij.1 ij.2) :
    encode R H (step B C E input z) = (s.extend ij parents).originalDefect := by
  rw [encode_step (incidenceMatrixInt p.sigma) R H B C E coupling history,
    initial, prefix, s.originalDefect_extend]
  rfl

/-- Every successful actual source execution is reconstructed, at arbitrary
depth. The theorem does not substitute a free edge word for a legal witness. -/
theorem coupled_coordinates_along (p : SourceData) {d r : ℕ}
    (R : Matrix (Fin p.N) (Fin d) ℤ) (H : Matrix (Fin p.N) (Fin r) ℤ)
    (B : Matrix (Fin d) (Fin d) ℤ) (C : Matrix (Fin r) (Fin r) ℤ)
    (E : Matrix (Fin r) (Fin d) ℤ)
    (coupling : incidenceMatrixInt p.sigma * R = R * B + H * E)
    (history : incidenceMatrixInt p.sigma * H = H * C)
    (input : (pE p × pE p) → (Fin d → ℤ) × (Fin r → ℤ))
    (prefix : ∀ ij, encode R H (input ij) = sourceIncomingParikhIncrement p ij.1 ij.2)
    (es : List (pE p × pE p)) (s t : SeedWitness p)
    (z : (Fin d → ℤ) × (Fin r → ℤ))
    (initial : encode R H z = s.originalDefect)
    (actual : s.extendAlong? es = some t) :
    encode R H (coupledRun B C E input es z) = t.originalDefect := by
  induction es generalizing s t z with
  | nil =>
      have same : s = t := Option.some.inj actual
      subst t
      exact initial
  | cons ij es ih =>
      simp only [SeedWitness.extendAlong?] at actual
      split_ifs at actual with parents
      · change encode R H (coupledRun B C E input es (step B C E (input ij) z)) = _
        exact ih (s.extend ij parents) t (step B C E (input ij) z)
          (coupled_coordinates_extend p R H B C E coupling history s ij parents z
            (input ij) initial (prefix ij)) actual

/-- Two choices at the SAME actual parent write precisely the difference
of their original indexed prefix increments. -/
theorem alignment_original_difference (p : SourceData) (s : SeedWitness p)
    (ij kl : pE p × pE p) (first : Parents s.state ij) (second : Parents s.state kl) :
    (s.extend ij first).originalDefect - (s.extend kl second).originalDefect =
      sourceIncomingParikhIncrement p ij.1 ij.2 - sourceIncomingParikhIncrement p kl.1 kl.2 := by
  rw [s.originalDefect_extend, s.originalDefect_extend]
  abel

/-- This is an actual source interaction: distinct original increments
reach exactly the same arithmetic/labelled state. The generated memory is
in the ORIGINAL kernel and cannot occur for an irreducible original matrix.
No assertion that every obstruction has such a one-step collision is made. -/
theorem aligned_increment_collision_forces_original_reducibility
    (p : SourceData) (s : SeedWitness p) (ij kl : pE p × pE p)
    (first : Parents s.state ij) (second : Parents s.state kl)
    (aligned : (s.extend ij first).state = (s.extend kl second).state)
    (different : sourceIncomingParikhIncrement p ij.1 ij.2 ≠
      sourceIncomingParikhIncrement p kl.1 kl.2) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  apply sourceHistoryDifference_forces_original_reducibility p Set.univ
    (D := (s.extend ij first).originalDefect - (s.extend kl second).originalDefect)
  · exact ⟨s.extend ij first, s.extend kl second, Set.mem_univ _, aligned, rfl⟩
  · rw [alignment_original_difference]
    exact sub_ne_zero.mpr different

end SourcePairReturn

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
