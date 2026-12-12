import Foundations.Substitutions.Dynamics.OriginalHistoryMemory
import Foundations.Substitutions.Dynamics.OriginalModularCopy

/-!
# Driven interaction of original arithmetic and history actions

The source identities `M R = R B + H E` and `M H = H C` give an
actual triangular action, including the shared indexed prefix input.
This file retains that input at every depth. It does not assume that
non-coincidence supplies a nonzero coupling or a full-rank residue.

The stationary correction identity `C P + q E = P B` gives the exact
driven residue `q v - P u`. At a prime dividing q, an injective P makes
this residue recover the whole arithmetic coordinate modulo that prime.
This is a transfer of the arithmetic action, not by itself a theorem
about the complete coincidence predicate or persistent obstruction.
-/

namespace Foundations.Substitutions.ComponentActions.DrivenFactorInteraction

open Foundations.Substitutions.Dynamics.OriginalHistoryMemory

variable {K : Type*} [CommRing K] {n d r : ℕ} {Edge : Type*}

def encode (R : Matrix (Fin n) (Fin d) K) (H : Matrix (Fin n) (Fin r) K)
    (z : (Fin d → K) × (Fin r → K)) : Fin n → K :=
  R.mulVec z.1 + H.mulVec z.2

def step (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K) (digit : (Fin d → K) × (Fin r → K))
    (z : (Fin d → K) × (Fin r → K)) : (Fin d → K) × (Fin r → K) :=
  (B.mulVec z.1 + digit.1, C.mulVec z.2 + E.mulVec z.1 + digit.2)

def coupledRun (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K)
    (digit : Edge → (Fin d → K) × (Fin r → K)) :
    List Edge → ((Fin d → K) × (Fin r → K)) → ((Fin d → K) × (Fin r → K))
  | [], z => z
  | e :: es, z => coupledRun B C E digit es (step B C E (digit e) z)

theorem encode_step
    (M : Matrix (Fin n) (Fin n) K)
    (R : Matrix (Fin n) (Fin d) K) (H : Matrix (Fin n) (Fin r) K)
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K)
    (coupling : M * R = R * B + H * E) (history : M * H = H * C)
    (digit z : (Fin d → K) × (Fin r → K)) :
    encode R H (step B C E digit z) = M.mulVec (encode R H z) + encode R H digit := by
  simp only [encode, step, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    coupling, history, Matrix.add_mulVec]
  abel

/-- Reconstruction retains every supplied occurrence and its actual digit. -/
theorem encode_run
    (M : Matrix (Fin n) (Fin n) K)
    (R : Matrix (Fin n) (Fin d) K) (H : Matrix (Fin n) (Fin r) K)
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K)
    (coupling : M * R = R * B + H * E) (history : M * H = H * C)
    (digit : Edge → (Fin d → K) × (Fin r → K))
    (es : List Edge) (z : (Fin d → K) × (Fin r → K)) :
    encode R H (coupledRun B C E digit es z) =
      run M.mulVecLin (fun e => encode R H (digit e)) es (encode R H z) := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
      rw [coupledRun, ih, encode_step M R H B C E coupling history]
      rfl

theorem arithmetic_run
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K)
    (digit : Edge → (Fin d → K) × (Fin r → K))
    (es : List Edge) (z : (Fin d → K) × (Fin r → K)) :
    (coupledRun B C E digit es z).1 = run B.mulVecLin (fun e => (digit e).1) es z.1 := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
      rw [coupledRun, ih]
      rfl

def stationaryResidue (q : K) (P : Matrix (Fin r) (Fin d) K)
    (z : (Fin d → K) × (Fin r → K)) : Fin r → K :=
  q • z.2 - P.mulVec z.1

/-- The input term is retained: stationarity does not erase alignment data. -/
theorem stationaryResidue_step
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E P : Matrix (Fin r) (Fin d) K) (q : K)
    (stationary : C * P + q • E = P * B)
    (digit z : (Fin d → K) × (Fin r → K)) :
    stationaryResidue q P (step B C E digit z) =
      C.mulVec (stationaryResidue q P z) + stationaryResidue q P digit := by
  have applied := congrArg (fun T : Matrix (Fin r) (Fin d) K => T.mulVec z.1) stationary
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec] at applied
  simp only [stationaryResidue, step, smul_add, Matrix.mulVec_add,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [← applied]
  abel

/-- The complete driven secondary recurrence along an arbitrary indexed word. -/
theorem stationaryResidue_run
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E P : Matrix (Fin r) (Fin d) K) (q : K)
    (stationary : C * P + q • E = P * B)
    (digit : Edge → (Fin d → K) × (Fin r → K))
    (es : List Edge) (z : (Fin d → K) × (Fin r → K)) :
    stationaryResidue q P (coupledRun B C E digit es z) =
      run C.mulVecLin (fun e => stationaryResidue q P (digit e)) es
        (stationaryResidue q P z) := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
      rw [coupledRun, ih, stationaryResidue_step B C E P q stationary]
      rfl

/-- A change of integral reference is not an alignment intervention. The
same stationary residue survives when both coordinates and correction change. -/
theorem stationaryResidue_gauge (P Z : Matrix (Fin r) (Fin d) K) (q : K)
    (z : (Fin d → K) × (Fin r → K)) :
    stationaryResidue q (P - q • Z) (z.1, z.2 - Z.mulVec z.1) =
      stationaryResidue q P z := by
  simp only [stationaryResidue, smul_sub, Matrix.sub_mulVec, Matrix.smul_mulVec]
  abel

/-- Keeping the arithmetic input fixed isolates the complementary input
change made by two source alignments. Neither input is invented here. -/
theorem step_alignment_difference
    (B : Matrix (Fin d) (Fin d) K) (C : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin d) K)
    (first second z : (Fin d → K) × (Fin r → K))
    (sameArithmetic : first.1 = second.1) :
    (step B C E first z).1 = (step B C E second z).1 ∧
    (step B C E first z).2 - (step B C E second z).2 = first.2 - second.2 := by
  constructor
  · simp only [step, sameArithmetic]
  · simp only [step]
    abel

/-- A checked left inverse makes the transferred residue an actual decoder,
not merely a shared characteristic factor or a matching kernel dimension. -/
theorem recover_arithmetic_of_zero_scale
    (P : Matrix (Fin r) (Fin d) K) (left : Matrix (Fin d) (Fin r) K)
    (inverse : left * P = 1) (q : K) (zeroScale : q = 0)
    (z : (Fin d → K) × (Fin r → K)) :
    left.mulVec (stationaryResidue q P z) = -z.1 := by
  simp only [stationaryResidue, zeroScale, zero_smul, zero_sub,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]

theorem residue_separates_arithmetic_of_zero_scale
    (P : Matrix (Fin r) (Fin d) K) (left : Matrix (Fin d) (Fin r) K)
    (inverse : left * P = 1) (q : K) (zeroScale : q = 0)
    (z w : (Fin d → K) × (Fin r → K)) :
    stationaryResidue q P z = stationaryResidue q P w ↔ z.1 = w.1 := by
  constructor
  · intro same
    have equal := congrArg left.mulVec same
    rw [recover_arithmetic_of_zero_scale P left inverse q zeroScale,
      recover_arithmetic_of_zero_scale P left inverse q zeroScale] at equal
    exact neg_injective equal
  · intro same
    simp only [stationaryResidue, zeroScale, zero_smul, zero_sub, same]

end Foundations.Substitutions.ComponentActions.DrivenFactorInteraction
