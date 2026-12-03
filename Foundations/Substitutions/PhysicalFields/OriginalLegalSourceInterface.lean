import Mathlib
import Foundations.Substitutions.PhysicalFields.OriginalLegalWordSpace
import Foundations.Substitutions.PhysicalFields.MinimalSourceCoverPatch
import Foundations.Substitutions.Geometry.PhysicalWordRepointing

/-! The newly constructed ORIGINAL source supplies the literal language
and label inputs of earlier source theorems. Source-language realization
is a conclusion, not an assumption about a preselected abstract system. -/
namespace OriginalLegalSourceInterface
open OriginalLegalWordSpace StableSourceTransfer MinimalSourceCoverPatch
open Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.PhysicalWordRealization
variable {A : Type*} [Fintype A] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]

theorem sourceWord_eq_block (sigma : A → List A) (n : ℕ) (u : Space sigma) :
    sourceWord (originLabel sigma) n u=block u.val 0 n := by
  apply List.ext_getElem
  · simp
  · intro j hj₁ hj₂
    rw [sourceWord_getElem (originLabel sigma) n u j hj₁]
    change u.val (0+(j:ℤ))=((List.range n).map (fun k : ℕ => u.val (0+(k:ℤ))))[j]
    simp

/-- Every ACTUAL source word has an explicit original-iterate factor
witness, using exactly the existing Foundations LegalWord predicate. -/
theorem source_windows_actual_iterates (sigma : A → List A) :
    ∀ n (u : Space sigma), ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord (originLabel sigma) n u++q := by
  intro n u
  rw [sourceWord_eq_block]
  obtain ⟨N,a,p,q,he⟩ := u.property 0 n
  exact ⟨N,a,p,q,he.symm⟩

theorem word_shift_is_repoint (sigma : A → List A) (u : Space sigma) (k : ℤ) :
    toWord sigma ((k:ℤ) +ᵥ u)=(toWord sigma u).repoint k := rfl

/-- Physical endpoints and covering are CONSTRUCTED from the actual
source word and its original positive tile lengths. -/
noncomputable def physicalConfiguration (sigma : A → List A) (ell : A → ℝ)
    (hell : ∀ a, 0 < ell a) (u : Space sigma) (origin : ℝ) : Configuration sigma ell :=
  realizeWord sigma ell hell (toWord sigma u) origin

theorem physical_configuration_repoint (sigma : A → List A) (ell : A → ℝ)
    (hell : ∀ a, 0 < ell a) (u : Space sigma) (origin : ℝ) (k : ℤ) :
    physicalConfiguration sigma ell hell ((k:ℤ) +ᵥ u)
      (endpoint ell u.val origin k)=
      reindex (physicalConfiguration sigma ell hell u origin) k := by
  exact realization_repoint sigma ell hell (toWord sigma u) origin k

#print axioms sourceWord_eq_block
#print axioms source_windows_actual_iterates
#print axioms word_shift_is_repoint
#print axioms physicalConfiguration
#print axioms physical_configuration_repoint
end OriginalLegalSourceInterface
