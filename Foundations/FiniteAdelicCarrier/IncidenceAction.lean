import Mathlib
import Foundations.FiniteAdelicCarrier.IncidenceRealization
import Foundations.Spectral.PerronCoordinate

/-! The incidence action and its iterates on the finite-adelic realization. -/

namespace Foundations.FiniteAdelicCarrier

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Spectral
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

noncomputable def incidenceApplyFinitePart
    (S : PrimeFamily) (σ : Substitution A)
    (x : FinitePart (A := A) S) : FinitePart (A := A) S :=
  fun i => letI := Fact.mk (S.prime_fact i); fun a =>
    ∑ b, (incidenceMatrix σ a b : ℚ_[S.prime i]) * x i b

theorem latticeToFinitePart_incidence
    (S : PrimeFamily) (σ : Substitution A)
    (x : StrandLattice A) :
    latticeToFinitePart S ((incidenceMatrixInt σ).mulVec x) =
      incidenceApplyFinitePart S σ (latticeToFinitePart S x) := by
  funext i a
  letI : Fact (S.prime i).Prime := ⟨S.prime_fact i⟩
  simp [latticeToFinitePart, incidenceApplyFinitePart,
    incidenceMatrixInt, Matrix.mulVec, dotProduct]

noncomputable def incidenceAction
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (z : Carrier S P) : Carrier S P :=
  (incidenceApplyReal σ z.1, incidenceApplyFinitePart S σ z.2)

theorem embedLattice_incidence
    (S : PrimeFamily) (σ : Substitution A) (P : PerronData σ)
    (x : StrandLattice A) :
    Foundations.FiniteAdelicCarrier.embedLattice S P
        ((incidenceMatrixInt σ).mulVec x) =
      incidenceAction S P
        (Foundations.FiniteAdelicCarrier.embedLattice S P x) := by
  apply Prod.ext
  · simp only [Foundations.FiniteAdelicCarrier.embedLattice, incidenceAction]
    rw [latticeToReal_incidence, P.prs_incidence]
  · exact latticeToFinitePart_incidence S σ x

theorem prefixCarrier_substituteWord
    (S : PrimeFamily) (σ : Substitution A) (P : PerronData σ)
    (w : List A) :
    Foundations.FiniteAdelicCarrier.prefixCarrier S P (substituteWord σ w) =
      incidenceAction S P
        (Foundations.FiniteAdelicCarrier.prefixCarrier S P w) := by
  unfold Foundations.FiniteAdelicCarrier.prefixCarrier
  rw [wordVector_substituteWord]
  exact embedLattice_incidence S σ P _

noncomputable def carrierAdvance
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ) :
    ℕ → Carrier S P → Carrier S P
  | 0, z => z
  | n + 1, z => incidenceAction S P (carrierAdvance S P n z)

theorem embedLattice_advance
    (S : PrimeFamily) {σ : Substitution A} (P : PerronData σ)
    (n : ℕ) (x : StrandLattice A) :
    Foundations.FiniteAdelicCarrier.embedLattice S P
        (Foundations.LevelNaturality.advance (incidenceMatrixInt σ) n x) =
      carrierAdvance S P n
        (Foundations.FiniteAdelicCarrier.embedLattice S P x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Foundations.LevelNaturality.advance_succ, carrierAdvance]
      rw [embedLattice_incidence, ih]

end Foundations.FiniteAdelicCarrier
