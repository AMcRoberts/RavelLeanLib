import Foundations.Substitutions.IrreducibleReturnLattice

/-! # Layer rigidity: a lattice-equivariant layering of the sheets has one layer

The sheets of the multiple tiling are prism configurations indexed by `Q × B` (a lattice point
and a letter).  A *layering* labels each prism by a layer in `K`, compatibly with the lattice:
shifting by `q₀` permutes the labels by `ρ q₀`.  Along one sheet the prisms follow the Parikh
path of a legal word, so two occurrences of one letter at Parikh positions `q` and `q + Y` lie in
the same layer; equivariance then says `ρ Y` fixes that layer.

`one_layer`: if every layer contains such a pair for each generator `Y` of the return lattice,
the returns generate the whole lattice, and every layer contains every letter, then there is at
most one layer.  No eigenvalue theory, continuity, or Pisot property is used: the return lattice
already rules out every permutation of layers, and then a layer is a set of letters, which a
legal sheet (containing every letter) cannot split.

`one_layer_of_irreducible`: with `Q = A → ℤ` and the legal return vectors of `σ`, the
generation hypothesis is `returnLattice_eq_top` (original irreducibility plus a language
certificate).
-/

namespace Foundations.Substitutions.Geometry.LayerRigidity

variable {Q B K : Type*} [AddCommGroup Q]

/-- A lattice-equivariant layering of prisms. -/
structure Layering (Q B K : Type*) [AddCommGroup Q] where
  layer : Q × B → K
  ρ : Q →+ Additive (Equiv.Perm K)
  equivariant : ∀ q q₀ b, layer (q + q₀, b) = (Additive.toMul (ρ q₀)) (layer (q, b))

namespace Layering

variable (L : Layering Q B K)

/-- A return carried inside one layer fixes that layer. -/
theorem ρ_fixes {Y : Q} {k : K} {q : Q} {b : B} (h1 : L.layer (q, b) = k)
    (h2 : L.layer (q + Y, b) = k) : (Additive.toMul (L.ρ Y)) k = k := by
  rw [← h1, ← L.equivariant, h1, h2]

/-- Returns present in every layer act trivially. -/
theorem ρ_eq_zero_of_return {Y : Q}
    (hY : ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k) : L.ρ Y = 0 := by
  have : Additive.toMul (L.ρ Y) = 1 := by
    ext k
    obtain ⟨q, b, h1, h2⟩ := hY k
    simpa using L.ρ_fixes h1 h2
  simpa using congrArg Additive.ofMul this

/-- If the returns present in every layer generate the lattice, the layering is invariant. -/
theorem ρ_trivial (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k) :
    ∀ q, L.ρ q = 0 := by
  have hle : AddSubgroup.closure R ≤ L.ρ.ker :=
    (AddSubgroup.closure_le _).2 fun Y hY => L.ρ_eq_zero_of_return (hret Y hY)
  intro q
  have : q ∈ L.ρ.ker := by rw [hgen] at hle; exact hle trivial
  exact this

/-- Then a prism's layer depends only on its letter. -/
theorem layer_eq_letter (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (q : Q) (b : B) : L.layer (q, b) = L.layer (0, b) := by
  have h := L.equivariant 0 q b
  rw [zero_add, L.ρ_trivial R hgen hret q] at h
  simpa using h

/-- **Layer rigidity.**  An equivariant layering whose layers each carry every return and every
letter has at most one layer. -/
theorem one_layer [Nonempty B] (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (hall : ∀ (k : K) (b : B), ∃ q, L.layer (q, b) = k) : Subsingleton K := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨fun k₁ k₂ => ?_⟩
  obtain ⟨q₁, h₁⟩ := hall k₁ b
  obtain ⟨q₂, h₂⟩ := hall k₂ b
  rw [← h₁, ← h₂, L.layer_eq_letter R hgen hret q₁ b, L.layer_eq_letter R hgen hret q₂ b]

end Layering

open Foundations.WordSubstitution Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.AdjacencyCoboundary

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- **Layer rigidity for an irreducible substitution.**  For a substitution with irreducible
characteristic polynomial (and a language certificate), a lattice-equivariant layering of its
prisms in which every layer carries every legal return and every letter has a single layer. -/
theorem one_layer_of_irreducible (σ : Substitution A)
    (C : IrreducibleReturnLattice.LanguageCertificate σ)
    (hirr : Irreducible (actionLin σ).charpoly) (β : ℝ) (hb : 1 < β)
    (hroot : Polynomial.aeval β (actionLin σ).charpoly = 0)
    (L : Layering (Lattice (A := A)) A K)
    (hret : ∀ Y, Nonempty (ReturnWitness σ Y) →
      ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (hall : ∀ (k : K) (b : A), ∃ q, L.layer (q, b) = k) : Subsingleton K := by
  refine L.one_layer {v | Nonempty (ReturnWitness σ v)} ?_ (fun Y hY => hret Y hY) hall
  have := IrreducibleReturnLattice.returnLattice_eq_top σ C hirr β hb hroot
  simpa [returnLattice] using this

end Foundations.Substitutions.Geometry.LayerRigidity
