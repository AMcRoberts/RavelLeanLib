import Mathlib
import Foundations.Substitutions.Geometry.QNativeAdelicRealization
import Foundations.Substitutions.Geometry.ExactGamma
import Foundations.Spectral.PerronData
import Foundations.AdelicPowerBasis
import Foundations.WordSubstitution
import Foundations.FiniteAdelicCarrier.PrefixSuffixCore

namespace Foundations.Substitutions.Geometry.ExactGamma

/-!
# Transporting Perron/expanding/descent data across `σ₁ = σ₂`

A construction is often stated for a named substitution, while the boundary's ambient types
are stated for `Foundations.Substitutions.derivedSubstitution (S.at o l) p`. These are
*equal*, but `PerronData`/
`QNativeExpandingRealization`/`ExactGammaDescent` are all indexed by the
substitution, so moving a value across that equality needs an explicit
`subst`-based transport (plain `▸` fails to find the right motive once the
substitution is nested inside a type synonym).

Generic over any `Substitution B`/`ExactPowerBasisRing` -- no schema
reference anywhere -- so this lives with `PerronData`/`ExactGamma` in
`Foundations`, not in `Implementation`.
-/

open Foundations.FiniteAdelicCarrier.Executable
open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics
open Foundations.Spectral

noncomputable def transportPerronData {B : Type*} [Fintype B] [DecidableEq B]
    {σ1 σ2 : Substitution B} (heq : σ1 = σ2) (P : PerronData σ1) : PerronData σ2 := by
  subst heq; exact P

noncomputable def transportExpanding {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ1 σ2 : Substitution B} (heq : σ1 = σ2)
    {P : PerronData σ1} {AT : AlphabetTable B} {weight : B → ZVector}
    (E : QNativeExpandingRealization R P AT weight) :
    QNativeExpandingRealization R (transportPerronData heq P) AT weight := by
  unfold transportPerronData
  subst heq
  exact E

noncomputable def transportGammaDescent {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ1 σ2 : Substitution B} (heq : σ1 = σ2)
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P : PerronData σ1} {E : QNativeExpandingRealization R P AT weight}
    {dual : Set (QCoordinateState R.rank × B) → Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : ExactGammaDescent R σ1 AT weight P E dual lowerFaces) :
    ExactGammaDescent R σ2 AT weight (transportPerronData heq P)
      (transportExpanding heq E) dual lowerFaces := by
  unfold transportPerronData transportExpanding
  subst heq
  exact D

/-- **The targeted version**, parametrized directly by the *destination*
`P2`/`E2` (linked to the source via `hP`/`hE`) rather than composing two
transports after the fact -- avoids the "double transport doesn't
syntactically cancel" issue `transportGammaDescent ∘ transportGammaDescent`
runs into once `P2`/`E2` are pre-existing opaque terms. -/
noncomputable def transportGammaDescent' {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ1 σ2 : Substitution B} (heq : σ1 = σ2)
    {AT : AlphabetTable B} {weight : B → ZVector}
    {P1 : PerronData σ1} {E1 : QNativeExpandingRealization R P1 AT weight}
    {P2 : PerronData σ2} (hP : P2 = transportPerronData heq P1)
    {E2 : QNativeExpandingRealization R P2 AT weight} (hE : HEq E2 (transportExpanding heq E1))
    {dual : Set (QCoordinateState R.rank × B) → Set (QCoordinateState R.rank × B)}
    {lowerFaces : Set (QCoordinateState R.rank × B)}
    (D : ExactGammaDescent R σ1 AT weight P1 E1 dual lowerFaces) :
    ExactGammaDescent R σ2 AT weight P2 E2 dual lowerFaces := by
  subst heq
  subst hP
  obtain rfl := eq_of_heq hE
  exact D

theorem transportPerronData_symm_transportPerronData {B : Type*} [Fintype B] [DecidableEq B]
    {σ1 σ2 : Substitution B} (heq : σ1 = σ2) (P : PerronData σ1) :
    transportPerronData heq.symm (transportPerronData heq P) = P := by
  subst heq
  rfl

theorem transportExpanding_symm_transportExpanding {B : Type*} [Fintype B] [DecidableEq B]
    {R : ExactPowerBasisRing} {σ1 σ2 : Substitution B} (heq : σ1 = σ2)
    {P : PerronData σ1} {AT : AlphabetTable B} {weight : B → ZVector}
    (E : QNativeExpandingRealization R P AT weight) :
    HEq (transportExpanding heq.symm (transportExpanding heq E)) E := by
  subst heq
  rfl

end Foundations.Substitutions.Geometry.ExactGamma
