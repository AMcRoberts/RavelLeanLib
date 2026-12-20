import Implementation.Substitutions.SourceContactSignatureJet
import Foundations.Substitutions.Dynamics.AffineHistoryMoments

/-! Full moments of literal source histories. They retain original counts
before any arithmetic or local-place projection. A common geometric bucket
can contain several histories; a representative is never substituted for
that distribution. Nonzero positive conditional variance supplies an actual
original history discrepancy, and therefore ORIGINAL reducibility. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable
open AffineHistoryMoments

namespace SourcePairReturn

variable {R I : Type*} [CommRing R] [Fintype I]

def SeedWitness.momentCounts {p : SourceData} (s : SeedWitness p) : Fin p.N → R :=
  fun a => (s.originalDefect a : R)

def sourceMoments {p : SourceData} (history : I → SeedWitness p) (weight : I → R) :=
  moments weight (fun i => (history i).momentCounts)

/-- The exact source constructor realizes the coefficient-ring-generic
moment law, including at finite places and for singular original incidence. -/
theorem sourceMoments_extend {p : SourceData} (history : I → SeedWitness p)
    (weight : I → R) (ij : pE p × pE p)
    (parents : ∀ i, Parents (history i).state ij) :
    sourceMoments (fun i => (history i).extend ij (parents i)) weight=
      advance ((incidenceMatrixInt p.sigma).map (Int.castRingHom R))
        (fun a => (sourceIncomingParikhIncrement p ij.1 ij.2 a : R))
        (sourceMoments history weight) := by
  unfold sourceMoments
  rw [advance_moments]
  congr 1
  funext i a
  have he := congrFun ((history i).originalDefect_extend ij (parents i)) a
  have casted := congrArg (fun z : ℤ => (z : R)) he
  simpa [SeedWitness.momentCounts,sourceOriginalAction,Matrix.mulVec,dotProduct] using casted

theorem source_variance_zero_iff {p : SourceData} (history : I → SeedWitness p)
    (weight : I → ℝ) (positive : ∀ i, 0 < weight i) :
    varianceNumerator (sourceMoments history weight)=0 ↔
      ∀ i j, (history i).originalDefect=(history j).originalDefect := by
  have pair := pairSpread_eq_moments weight (fun i => (history i).momentCounts (R := ℝ))
  have equivalence := pairSpread_zero_iff weight (fun i => (history i).momentCounts (R := ℝ)) positive
  constructor
  · intro zero
    have spread : pairSpread weight (fun i => (history i).momentCounts (R := ℝ))=0 := by
      rw [pair]
      change 2*varianceNumerator (sourceMoments history weight)=0
      rw [zero,mul_zero]
    intro i j
    ext a
    have he := congrFun (equivalence.mp spread i j) a
    change ((history i).originalDefect a : ℝ)=((history j).originalDefect a : ℝ) at he
    exact_mod_cast he
  · intro same
    have spread : pairSpread weight (fun i => (history i).momentCounts (R := ℝ))=0 := by
      apply equivalence.mpr
      intro i j
      ext a
      simp only [SeedWitness.momentCounts,same i j]
    rw [pair] at spread
    change 2*varianceNumerator (sourceMoments history weight)=0 at spread
    linarith

/-- Extract finite actual witnesses from positive conditional variance.
For a fixed-root frontier their common global return is retained by the
source construction; the algebra does not identify different returns. -/
theorem source_nonzero_variance_witness {p : SourceData} (history : I → SeedWitness p)
    (weight : I → ℝ) (positive : ∀ i, 0 < weight i)
    (nonzero : varianceNumerator (sourceMoments history weight)≠0) :
    ∃ i j, (history i).originalDefect≠(history j).originalDefect := by
  classical
  by_contra absent
  apply nonzero
  apply (source_variance_zero_iff history weight positive).mpr
  intro i j
  by_contra different
  exact absent ⟨i,j,different⟩

theorem source_nonzero_variance_forces_original_reducibility {p : SourceData}
    (history : I → SeedWitness p) (weight : I → ℝ) (positive : ∀ i, 0 < weight i)
    (sameState : ∀ i j, (history i).state=(history j).state)
    (nonzero : varianceNumerator (sourceMoments history weight)≠0) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  obtain ⟨i,j,different⟩ := source_nonzero_variance_witness history weight positive nonzero
  exact sourceHistoryDifference_forces_original_reducibility p Set.univ
    ⟨history i,history j,Set.mem_univ _,sameState i j,rfl⟩ (sub_ne_zero.mpr different)

/-- The synchronized detector uses two DIFFERENT actual child choices.
Its digit is their original prefix difference; no common-address condition
is silently imposed on the two histories. -/
theorem SeedWitness.synchronized_count_extend {p : SourceData} (s t : SeedWitness p)
    (ij kl : pE p × pE p) (sparent : Parents s.state ij) (tparent : Parents t.state kl) :
    (s.extend ij sparent).originalDefect-(t.extend kl tparent).originalDefect=
      sourceOriginalAction p (s.originalDefect-t.originalDefect)+
        (sourceIncomingParikhIncrement p ij.1 ij.2-sourceIncomingParikhIncrement p kl.1 kl.2) := by
  rw [s.originalDefect_extend,t.originalDefect_extend,map_sub]
  abel

theorem SeedWitness.synchronized_return_extend {p : SourceData} (s t : SeedWitness p)
    (sameReturn : s.globalReturn=t.globalReturn)
    (ij kl : pE p × pE p) (sparent : Parents s.state ij) (tparent : Parents t.state kl) :
    (s.extend ij sparent).globalReturn=(t.extend kl tparent).globalReturn := by
  rw [s.extend_globalReturn,t.extend_globalReturn,sameReturn]

end SourcePairReturn

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
