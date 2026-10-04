import Mathlib
import Foundations.NaturalExtensionDynamics
import Foundations.Spectral.PerronCoordinate
import Foundations.Substitutions.Dynamics.CoincidenceWitness

/-!
# Finite-place incidence realization

The constructor-facing finite residue snapshots and their semantic realization
in the real contracting coordinate together with the selected finite places.
The exact source is always the integer lattice address; local coordinates are
derived views and are never independent constructor fields.
-/

namespace Foundations.FiniteAdelicCarrier

open Foundations
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Spectral
open scoped BigOperators Matrix

variable {A : Type*} [Fintype A] [DecidableEq A]

namespace Executable

def latticeToResidues (S : PrimeFamily) (precision : Precision S)
    (x : StrandLattice A) : ResiduePart A S precision :=
  fun i a => (x a : ZMod (modulus S precision i))

structure ExactReturnSnapshot (A : Type*) (S : PrimeFamily)
    (precision : Precision S) where
  lattice : StrandLattice A

def ExactReturnSnapshot.residues
    {S : PrimeFamily} {precision : Precision S}
    (q : ExactReturnSnapshot A S precision) : ResiduePart A S precision :=
  latticeToResidues S precision q.lattice

def snapshotOfLattice (S : PrimeFamily) (precision : Precision S)
    (x : StrandLattice A) : ExactReturnSnapshot A S precision :=
  ⟨x⟩

omit [Fintype A] [DecidableEq A] in
@[simp] theorem snapshotOfLattice_lattice (S : PrimeFamily)
    (precision : Precision S) (x : StrandLattice A) :
    (snapshotOfLattice S precision x).lattice = x := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem snapshotOfLattice_residues (S : PrimeFamily)
    (precision : Precision S) (x : StrandLattice A) :
    (snapshotOfLattice S precision x).residues =
      latticeToResidues S precision x := rfl

def advanceSnapshot (S : PrimeFamily) (precision : Precision S)
    (σ : Substitution A) (q : ExactReturnSnapshot A S precision) :
    ExactReturnSnapshot A S precision :=
  snapshotOfLattice S precision ((incidenceMatrixInt σ).mulVec q.lattice)

@[simp] theorem advanceSnapshot_lattice (S : PrimeFamily)
    (precision : Precision S) (σ : Substitution A)
    (q : ExactReturnSnapshot A S precision) :
    (advanceSnapshot S precision σ q).lattice =
      (incidenceMatrixInt σ).mulVec q.lattice := rfl

def prefixLatticeApproximation (w : List A) : List (StrandLattice A) :=
  (List.range (w.length + 1)).map (fun k => wordVector (w.take k))

def levelLatticeApproximation (σ : Substitution A) (n : ℕ) (a : A) :
    List (StrandLattice A) :=
  prefixLatticeApproximation (substituteIterate σ n a)

def levelReturnSnapshots (S : PrimeFamily) (precision : Precision S)
    (σ : Substitution A) (n : ℕ) (a : A) :
    List (ExactReturnSnapshot A S precision) :=
  (levelLatticeApproximation σ n a).map (snapshotOfLattice S precision)

def incidenceCharpolyData {n : ℕ}
    (σ : Substitution (Fin n)) : Array ℤ :=
  Foundations.RauzyAdelic.siegelIncidenceCharpolyFLV σ

def determinantPrimeSupport {n : ℕ}
    (σ : Substitution (Fin n)) : Finset ℕ :=
  (Nat.factorization
    (Int.natAbs ((incidenceCharpolyData σ).getD 0 0))).support

end Executable

noncomputable def latticeToFinitePart
    (S : PrimeFamily) (x : StrandLattice A) : FinitePart (A := A) S :=
  fun i => haveI := Fact.mk (S.prime_fact i); fun a =>
    @Int.cast (ℚ_[S.prime i]) _ (x a)

omit [Fintype A] [DecidableEq A] in
theorem latticeToFinitePart_add
    (S : PrimeFamily) (x y : StrandLattice A) :
    latticeToFinitePart S (x + y) =
      fun i => latticeToFinitePart S x i + latticeToFinitePart S y i := by
  funext i a
  haveI := Fact.mk (S.prime_fact i)
  simp [latticeToFinitePart]

abbrev Carrier {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ) :=
  (A → ℝ) × FinitePart (A := A) S

noncomputable def embedLattice
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (x : StrandLattice A) : Carrier S P :=
  (P.prs (latticeToReal x), latticeToFinitePart S x)

@[simp] theorem embedLattice_arch
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (x : StrandLattice A) :
    (embedLattice S P x).1 = P.prs (latticeToReal x) := rfl

theorem embedLattice_injective_of_nonempty
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : 0 < S.count) :
    Function.Injective (embedLattice S P) := by
  intro x y hxy
  let i : Fin S.count := ⟨0, hne⟩
  haveI := Fact.mk (S.prime_fact i)
  funext a
  have hcoord : (x a : ℚ_[S.prime i]) = (y a : ℚ_[S.prime i]) :=
    congrArg (fun z => z.2 i a) hxy
  exact_mod_cast hcoord

noncomputable def prefixCarrier
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (w : List A) : Carrier S P :=
  embedLattice S P (wordVector w)

@[simp] theorem prefixCarrier_arch
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (w : List A) :
    (prefixCarrier S P w).1 = stablePrefixVector P w := rfl

theorem prefixCarrier_eq_iff_parikh_eq
    {σ : Substitution A} (S : PrimeFamily) (P : PerronData σ)
    (hne : 0 < S.count) {u v : List A} :
    prefixCarrier S P u = prefixCarrier S P v ↔ parikh u = parikh v := by
  constructor
  · intro h
    have hw : wordVector u = wordVector v :=
      embedLattice_injective_of_nonempty S P hne h
    funext a
    have ha : (parikh u a : ℤ) = (parikh v a : ℤ) := congrFun hw a
    exact_mod_cast ha
  · intro h
    apply congrArg (embedLattice S P)
    exact CoincidenceWitness.wordVector_eq_of_parikh_eq h

end Foundations.FiniteAdelicCarrier
