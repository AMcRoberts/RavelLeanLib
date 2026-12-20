import Implementation.Substitutions.SourceOriginalHistoryCarrier
import Foundations.Substitutions.Dynamics.ContactSignatureJet

/-!
# A finite-order contact detector on the actual four-prefix source carrier

The return comes from the literal same-label source witness. Original integer
jets and their explicit arithmetic projection are both retained. No phase,
adic unit direction, or original history kernel is identified silently.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable
open ContactSignatureJet

namespace SourcePairReturn

def SeedWitness.firstContactJet {p : SourceData} (s : SeedWitness p) : Fin p.N → ℤ :=
  firstJet s.plus.label s.minus.label

def SeedWitness.secondContactJet {p : SourceData} (s : SeedWitness p) :
    Matrix (Fin p.N) (Fin p.N) ℤ :=
  secondJet s.plus.pre s.minus.pre s.returnVector s.plus.label s.minus.label

theorem SeedWitness.secondContactJet_eq {p : SourceData} (s : SeedWitness p) :
    s.secondContactJet=outer s.originalDefect (marker s.minus.label) := by
  rw [SeedWitness.secondContactJet,secondJet_eq]
  rfl

/-- An explicit projection, not a redefinition of original memory. The
whole Q(beta) displacement remains before every local-place observation. -/
def SeedWitness.arithmeticContactJet {p : SourceData} (s : SeedWitness p)
    (a : Fin p.N) := sourceOriginalWeight p (fun i => s.secondContactJet i a)

theorem SeedWitness.arithmeticContactJet_eq {p : SourceData} (s : SeedWitness p)
    (a : Fin p.N) :
    s.arithmeticContactJet a=if a=s.minus.label then s.state.displacement else 0 := by
  unfold SeedWitness.arithmeticContactJet
  rw [s.secondContactJet_eq]
  by_cases same : a=s.minus.label
  · rw [if_pos same]
    have column : (fun i => outer s.originalDefect (marker s.minus.label) i a)=
        s.originalDefect := by
      ext i
      simp [outer,marker,same]
    rw [column,s.originalDefect_weight]
  · rw [if_neg same]
    have column : (fun i => outer s.originalDefect (marker s.minus.label) i a)=0 := by
      ext i
      simp [outer,marker,same]
    rw [column]
    exact (sourceOriginalWeightHom p).map_zero

/-- Faithful coincidence detection for ALL source substitutions. This
does not require ORIGINAL characteristic irreducibility. -/
theorem SeedWitness.coincident_iff_arithmetic_jets_zero {p : SourceData} (s : SeedWitness p) :
    Coincident s.state ↔ s.firstContactJet=0 ∧ (∀ a, s.arithmeticContactJet a=0) := by
  constructor
  · rintro ⟨labels,zero⟩
    refine ⟨(firstJet_zero_iff _ _).mpr labels,?_⟩
    intro a
    rw [s.arithmeticContactJet_eq]
    split_ifs <;> simp_all
  · rintro ⟨first,second⟩
    refine ⟨(firstJet_zero_iff _ _).mp first,?_⟩
    have h := second s.minus.label
    simpa [s.arithmeticContactJet_eq] using h

def SeedWitness.contactEnergy {p : SourceData} (s : SeedWitness p) : ℤ :=
  energy s.originalDefect s.plus.label s.minus.label

theorem SeedWitness.contactEnergy_zero_implies_coincident {p : SourceData}
    (s : SeedWitness p) (zero : s.contactEnergy=0) : Coincident s.state := by
  obtain ⟨labels,counts⟩ := (energy_zero_iff _ _ _).mp zero
  refine ⟨labels,?_⟩
  have h := s.originalDefect_weight
  rw [counts] at h
  have hz : sourceOriginalWeight p 0=0 := (sourceOriginalWeightHom p).map_zero
  exact h.symm.trans hz

theorem SeedWitness.contactEnergy_zero_iff_of_irreducible {p : SourceData}
    (s : SeedWitness p)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ))) :
    s.contactEnergy=0 ↔ Coincident s.state := by
  refine ⟨s.contactEnergy_zero_implies_coincident,?_⟩
  rintro ⟨labels,zero⟩
  apply (energy_zero_iff _ _ _).mpr
  refine ⟨labels,?_⟩
  apply sourceOriginalWeight_kernel_zero_of_irreducible p irreducible
  rw [s.originalDefect_weight,zero]

theorem SeedWitness.contactEnergy_ge_one_of_NC {p : SourceData}
    (s : SeedWitness p) (nc : ¬ Coincident s.state) : 1 ≤ s.contactEnergy := by
  apply energy_ge_one_of_noncontact
  intro h
  exact nc (s.contactEnergy_zero_implies_coincident ((energy_zero_iff _ _ _).mpr h))

/-- The true source law includes digit work and marked child charge.
It is not the unforced homogeneous Lie multiplier recurrence. -/
theorem SeedWitness.contactEnergy_extend {p : SourceData} (s : SeedWitness p)
    (ij : pE p × pE p) (parents : Parents s.state ij) :
    (s.extend ij parents).contactEnergy=
      squareMass (sourceOriginalAction p s.originalDefect)+
      2*(∑ i, sourceOriginalAction p s.originalDefect i*sourceIncomingParikhIncrement p ij.1 ij.2 i)+
      squareMass (sourceIncomingParikhIncrement p ij.1 ij.2)+
      squareMass (firstJet (pletter p ij.1) (pletter p ij.2)) := by
  change energy (s.extend ij parents).originalDefect _ _=_
  rw [s.originalDefect_extend]
  unfold energy
  rw [squareMass_affine]
  rfl

/-- The difference of two ACTUAL histories over the same observed state
is precisely original memory in this marked jet, not a new tensor factor. -/
theorem SeedWitness.same_state_jet_difference {p : SourceData}
    (s t : SeedWitness p) (same : s.state=t.state) :
    s.secondContactJet-t.secondContactJet=
      outer (s.originalDefect-t.originalDefect) (marker s.minus.label) := by
  have labels : s.minus.label=t.minus.label := congrArg State.minus same
  rw [s.secondContactJet_eq,t.secondContactJet_eq,← labels]
  ext i j
  simp only [outer,Matrix.sub_apply,Pi.sub_apply]
  ring

theorem SeedWitness.same_state_jet_difference_nonzero_iff {p : SourceData}
    (s t : SeedWitness p) (same : s.state=t.state) :
    s.secondContactJet-t.secondContactJet≠0 ↔ s.originalDefect≠t.originalDefect := by
  rw [s.same_state_jet_difference t same,ne_eq,outer_marker_zero_iff,sub_eq_zero]

theorem SeedWitness.same_state_jet_difference_forces_original_reducibility {p : SourceData}
    (s t : SeedWitness p) (same : s.state=t.state)
    (different : s.secondContactJet-t.secondContactJet≠0) :
    ¬ Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)) := by
  apply sourceHistoryDifference_forces_original_reducibility p Set.univ
    (D := s.originalDefect-t.originalDefect)
  · exact ⟨s,t,Set.mem_univ _,same,rfl⟩
  · exact sub_ne_zero.mpr ((s.same_state_jet_difference_nonzero_iff t same).mp different)

/-- Positive NC mass has positive UNRESCALED detector energy at every
finite frontier. This is a source witness theorem, with no depth bound. -/
theorem nc_frontier_energy_lower_bound {p : SourceData} {I : Type*} [Fintype I]
    (witness : I → SeedWitness p) (mass : I → ℝ) (nonnegative : ∀ i, 0 ≤ mass i)
    (nc : ∀ i, ¬ Coincident (witness i).state) :
    (∑ i, mass i) ≤ ∑ i, mass i*(witness i).contactEnergy := by
  apply Finset.sum_le_sum
  intro i hi
  have bound : (1 : ℝ)≤(witness i).contactEnergy := by
    exact_mod_cast (witness i).contactEnergy_ge_one_of_NC (nc i)
  nlinarith [nonnegative i]

end SourcePairReturn

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
