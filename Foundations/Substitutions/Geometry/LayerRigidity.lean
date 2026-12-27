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

`layer_factors` / `layer_periodic`: WITHOUT any generation hypothesis, layers are invariant
under the subgroup the carried returns generate (for a substitution with a language
certificate: under every `Mʳ v - Mˢ v`), and the layers are a quotient of the index.

`one_layer_of_irreducible`: with `Q = A → ℤ` and the legal return vectors of `σ`, the
generation hypothesis is `returnLattice_eq_top` (no eventually periodic vector plus a language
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

/-- **Every layering.** The returns carried in every layer act trivially on the whole
subgroup they generate. -/
theorem closure_le_ker (R : Set Q)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k) :
    AddSubgroup.closure R ≤ L.ρ.ker :=
  (AddSubgroup.closure_le _).2 fun Y hY => L.ρ_eq_zero_of_return (hret Y hY)

/-- **Every layering.** A layer is invariant under every vector of the generated subgroup. -/
theorem layer_add_mem (R : Set Q)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    {Y : Q} (hY : Y ∈ AddSubgroup.closure R) (q : Q) (b : B) :
    L.layer (q + Y, b) = L.layer (q, b) := by
  have h0 : L.ρ Y = 0 := L.closure_le_ker R hret hY
  rw [L.equivariant, h0]
  simp

/-- **Every layering.** For each letter the layer descends to the quotient by the generated
subgroup, and when every layer meets every letter this quotient maps ONTO the layers. So the
layers are at most the index of the subgroup the carried returns generate. -/
theorem layer_factors (R : Set Q)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (b : B) :
    ∃ F : Q ⧸ AddSubgroup.closure R → K,
      (∀ q : Q, F (q : Q ⧸ AddSubgroup.closure R) = L.layer (q, b)) ∧
      ((∀ k : K, ∃ q, L.layer (q, b) = k) → Function.Surjective F) := by
  refine ⟨Quotient.lift (s := QuotientAddGroup.leftRel (AddSubgroup.closure R))
    (fun q => L.layer (q, b)) (fun x y hxy => ?_), fun q => rfl, fun hall k => ?_⟩
  · have hm : -x + y ∈ AddSubgroup.closure R := (QuotientAddGroup.leftRel_apply).1 hxy
    have := L.layer_add_mem R hret hm x b
    rw [add_neg_cancel_left] at this
    exact this.symm
  · obtain ⟨q, hq⟩ := hall k
    exact ⟨(q : Q ⧸ AddSubgroup.closure R), hq⟩

/-- If the returns present in every layer generate the lattice, the layering is invariant. -/
theorem ρ_trivial (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k) :
    ∀ q, L.ρ q = 0 := fun q => L.closure_le_ker R hret (hgen ▸ AddSubgroup.mem_top q)

/-- Then a prism's layer depends only on its letter. -/
theorem layer_eq_letter (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (q : Q) (b : B) : L.layer (q, b) = L.layer (0, b) := by
  have h := L.layer_add_mem R hret (hgen ▸ AddSubgroup.mem_top q) 0 b
  rwa [zero_add] at h

/-- **Layer rigidity.**  An equivariant layering whose layers each carry every return and every
letter has at most one layer: the case `closure R = ⊤` of `layer_factors`. -/
theorem one_layer [Nonempty B] (R : Set Q) (hgen : AddSubgroup.closure R = ⊤)
    (hret : ∀ Y ∈ R, ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (hall : ∀ (k : K) (b : B), ∃ q, L.layer (q, b) = k) : Subsingleton K := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨F, -, onto⟩ := L.layer_factors R hret b
  have hF := onto (fun k => hall k b)
  refine ⟨fun k₁ k₂ => ?_⟩
  obtain ⟨x₁, rfl⟩ := hF k₁
  obtain ⟨x₂, rfl⟩ := hF k₂
  congr 1
  induction x₁ using QuotientAddGroup.induction_on with
  | H q₁ =>
    induction x₂ using QuotientAddGroup.induction_on with
    | H q₂ => exact QuotientAddGroup.eq.2 (hgen ▸ AddSubgroup.mem_top _)

end Layering

open Foundations.WordSubstitution Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.AdjacencyCoboundary
open scoped Matrix

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

/-- **Every substitution with a language certificate, no spectral hypothesis.** A
lattice-equivariant layering in which every layer carries every legal return is invariant
under `Mʳ v - Mˢ v` for every lattice vector `v`, with `first^[r] = first^[s]` any period of
the certificate's first-letter map; each letter's layer descends to the quotient by the
return lattice, onto the layers when every layer meets every letter. -/
theorem layer_periodic (σ : Substitution A)
    (C : IrreducibleReturnLattice.LanguageCertificate σ)
    {r s : ℕ} (heq : C.first^[r] = C.first^[s])
    (L : Layering (Lattice (A := A)) A K)
    (hret : ∀ Y, Nonempty (ReturnWitness σ Y) →
      ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (v q : Lattice (A := A)) (b : A) :
    L.layer (q + (((incidenceMatrixInt σ)^r) *ᵥ v - ((incidenceMatrixInt σ)^s) *ᵥ v), b) =
      L.layer (q, b) := by
  refine L.layer_add_mem {v | Nonempty (ReturnWitness σ v)} (fun Y hY => hret Y hY) ?_ q b
  have := IrreducibleReturnLattice.pow_sub_pow_mem_returnLattice σ C heq v
  simpa [returnLattice] using this

/-- **Layer rigidity for an aperiodic substitution.**  For a substitution with no eventually
periodic vector (no eigenvalue `0` or root of unity; irreducibility with a Perron root is one
instance) and a language certificate, a lattice-equivariant layering of its
prisms in which every layer carries every legal return and every letter has a single layer. -/
theorem one_layer_of_irreducible (σ : Substitution A)
    (C : IrreducibleReturnLattice.LanguageCertificate σ)
    (aper : NoPeriodicVector (actionLin σ))
    (L : Layering (Lattice (A := A)) A K)
    (hret : ∀ Y, Nonempty (ReturnWitness σ Y) →
      ∀ k : K, ∃ q b, L.layer (q, b) = k ∧ L.layer (q + Y, b) = k)
    (hall : ∀ (k : K) (b : A), ∃ q, L.layer (q, b) = k) : Subsingleton K := by
  refine L.one_layer {v | Nonempty (ReturnWitness σ v)} ?_ (fun Y hY => hret Y hY) hall
  have := IrreducibleReturnLattice.returnLattice_eq_top σ C aper
  simpa [returnLattice] using this

end Foundations.Substitutions.Geometry.LayerRigidity
