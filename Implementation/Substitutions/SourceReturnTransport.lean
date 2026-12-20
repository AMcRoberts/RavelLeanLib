import Implementation.Substitutions.SourceReturnCharge
import Foundations.WordSubstitution.ReturnTransport

/-!
# Original-source return separation for arbitrary transport operators

This consumes the SAME finite original source word as SourceData.returnChecked.
All admitted primitive original-irreducible Pisot substitutions have such a
word by uniform_return_data_complete. No Parry, unit, dimension, order or
commutativity restriction is introduced.

No theorem below asserts that a closed NC class supplies a multiplicative
transport, or that its hidden action is blind to actual source returns.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.WordSubstitution.ReturnTransport

namespace SourcePairReturn

def returnTestWord (p : SourceData) : List (Fin p.N) :=
  Foundations.WordSubstitution.substituteIterate p.sigma p.returnDepth ⟨0,p.N_pos⟩

theorem returnTestWord_certificate (p : SourceData) :
    (∀ a, ∃ b, Adjacent (returnTestWord p) a b) ∧
    ∀ a b, Relation.EqvGen (SharedLeftNeighbour (returnTestWord p)) a b := by
  have checked := p.returnChecked
  simp only [UniformSourceLanguage.returnCheck,decide_eq_true_eq] at checked
  exact checked

theorem source_returnBlind_iff_trivial (p : SourceData)
    {G : Type*} [LeftCancelMonoid G] (g : Fin p.N → G) :
    ReturnBlind g (returnTestWord p) ↔ ∀ a, g a = 1 :=
  returnBlind_iff_letters_eq_one g (returnTestWord p)
    (returnTestWord_certificate p).1 (returnTestWord_certificate p).2

/-- Exact finite producer, usable for matrix and permutation transports.
It retains TWO actual same-label occurrence indices in the source word. -/
def sourceDetectingReturn (p : SourceData) {G : Type*} [LeftCancelMonoid G] [DecidableEq G]
    (g : Fin p.N → G) : Option (Fin (returnTestWord p).length × Fin (returnTestWord p).length) :=
  findDetectingReturn g (returnTestWord p)

theorem sourceDetectingReturn_sound (p : SourceData)
    {G : Type*} [LeftCancelMonoid G] [DecidableEq G] (g : Fin p.N → G)
    (ij : Fin (returnTestWord p).length × Fin (returnTestWord p).length)
    (found : sourceDetectingReturn p g = some ij) :
    (returnTestWord p)[ij.1] = (returnTestWord p)[ij.2] ∧
      wordValue g ((returnTestWord p).take ij.1.val) ≠
        wordValue g ((returnTestWord p).take ij.2.val) :=
  findDetectingReturn_sound g (returnTestWord p) ij found

/-- Original integer return payload of the computed pair. This is a
global return vector, not a local overlap separation or a kernel vector. -/
def detectedReturnVector (p : SourceData)
    (ij : Fin (returnTestWord p).length × Fin (returnTestWord p).length) :
    Foundations.Substitutions.Dynamics.StrandLattice (Fin p.N) :=
  Foundations.Substitutions.Dynamics.wordVector ((returnTestWord p).take ij.2.val) -
    Foundations.Substitutions.Dynamics.wordVector ((returnTestWord p).take ij.1.val)

def sourceDetectedReturnWitness (p : SourceData)
    {G : Type*} [LeftCancelMonoid G] [DecidableEq G] (g : Fin p.N → G)
    (ij : Fin (returnTestWord p).length × Fin (returnTestWord p).length)
    (found : sourceDetectingReturn p g = some ij) :
    ReturnWitness p.sigma (detectedReturnVector p ij) where
  root := ⟨0,p.N_pos⟩
  depth := p.returnDepth
  left := ij.1.val
  right := ij.2.val
  left_lt := ij.1.isLt
  right_lt := ij.2.isLt
  sameLabel := (sourceDetectingReturn_sound p g ij found).1
  vector := by
    simp [detectedReturnVector,
      Foundations.Substitutions.Dynamics.CoincidenceWitness.wordStrand_vertex,returnTestWord]

theorem sourceDetectingReturn_none_iff (p : SourceData)
    {G : Type*} [LeftCancelMonoid G] [DecidableEq G] (g : Fin p.N → G) :
    sourceDetectingReturn p g = none ↔ ∀ a, g a = 1 :=
  findDetectingReturn_none_iff_trivial g (returnTestWord p)
    (returnTestWord_certificate p).1 (returnTestWord_certificate p).2

/-- Integral return connectivity also kills finite-valued and adic
additive label phases. Rational characteristic-polynomial arguments alone
would not justify a statement in arbitrary characteristic. -/
theorem source_additive_cochain_trivial (p : SourceData)
    {G : Type*} [AddCommGroup G] (eta height : Fin p.N → G)
    (onPairs : ∀ a b, Adjacent (returnTestWord p) a b → eta a = height b-height a) :
    (∀ a, eta a = 0) ∧ ∀ a b, height a = height b := by
  have steps : ∀ a b, Adjacent (returnTestWord p) a b →
      Multiplicative.ofAdd (height b) =
        Multiplicative.ofAdd (height a) * Multiplicative.ofAdd (eta a) := by
    intro a b hab
    change height b = height a + eta a
    rw [onPairs a b hab]
    abel
  have same := heights_eq_of_steps (fun a => Multiplicative.ofAdd (eta a))
    (fun a => Multiplicative.ofAdd (height a)) (returnTestWord p)
    (returnTestWord_certificate p).2 steps
  have heights (a b : Fin p.N) : height a = height b := same a b
  refine ⟨?_,heights⟩
  intro a
  obtain ⟨b,hab⟩ := (returnTestWord_certificate p).1 a
  rw [onPairs a b hab,heights b a,sub_self]

/-- The earlier global rational charge interface is necessarily trivial
on SourceData. Its nontrivial virtual-source audit remains word-level data
outside this full-return certificate. It cannot be assumed to extract NC. -/
theorem source_returnCharge_trivial (p : SourceData) (C : ReturnCharge.Certificate p.sigma) :
    C.eta = 0 ∧ ∀ a b, C.height a = C.height b := by
  have hz := source_additive_cochain_trivial p C.eta C.height (by
    intro a b hab
    exact C.source_coboundary a b ⟨p.returnDepth,⟨0,p.N_pos⟩,hab⟩)
  exact ⟨funext hz.1,hz.2⟩

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
