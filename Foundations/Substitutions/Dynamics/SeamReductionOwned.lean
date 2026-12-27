import Foundations.Substitutions.Dynamics.SeamReduction
import Foundations.Substitutions.Dynamics.TrapOwnership

/-!
# The seam reduction, owned form

`SeamHolding` (`SeamReduction.lean`) quantifies over every finite child-closed non-coincident set and is false
for invertible Pisot substitutions (`not_seamHolding_doubling`, `VirtualTrapCounterexample.lean`): virtual
traps with offsets outside the lattice of lengths are seamless. The census only ever produced owned traps
(descending from a real overlap, offsets in the lattice), and its seam count supports the owned statement.

* `SeamHoldingOwned`: every owned trap holds a left or a right seam.
* `not_hasRealTrap_of_owned_seam_reduction`: `SeamHoldingOwned ∧ PrefixSC ∧ SuffixSC ⇒ ¬ HasRealTrap`.
* `pisotConjectureTrap_of_owned_seam_reduction`: the conjecture from these three for every invertible Pisot
  substitution.
-/

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- Every owned trap (descending from a real overlap) holds a left or a right seam. -/
def SeamHoldingOwned (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∀ T : Finset (Overlap n), σ.OwnedTrap β ℓ T → (∀ o ∈ T, IsOverlap ℓ o ∧ ¬ coincident o) →
    (∀ o ∈ T, ∀ c, σ.IsChild β ℓ o c → c ∈ T) →
    ∃ x y : Fin n, (x, y, (0 : ℝ)) ∈ T ∨ (x, y, ℓ x - ℓ y) ∈ T

/-- **Owned seam reduction.** -/
theorem not_hasRealTrap_of_owned_seam_reduction
    (hS : ∀ β ℓ, IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ → σ.SeamHoldingOwned β ℓ)
    (hP : σ.PrefixSC) (hQ : σ.SuffixSC) : ¬ σ.HasRealTrap := by
  classical
  rintro ⟨β, ℓ, hβP, hℓ, T, ⟨o₀, ho₀, hreal⟩, hT, hcl⟩
  have hβ : 0 < β := by linarith [hβP.2.1]
  set T' := T.filter (fun o => σ.Descends β ℓ o₀ o)
  have hsub : ∀ o ∈ T', o ∈ T := fun o ho => (Finset.mem_filter.1 ho).1
  have hown : σ.OwnedTrap β ℓ T' :=
    ⟨o₀, Finset.mem_filter.2 ⟨ho₀, Relation.ReflTransGen.refl⟩, hreal, fun o ho => (Finset.mem_filter.1 ho).2⟩
  have hclosed : ∀ o ∈ T', ∀ c, σ.IsChild β ℓ o c → c ∈ T' := fun o ho c hc =>
    Finset.mem_filter.2 ⟨hcl o (hsub o ho) c hc, (Finset.mem_filter.1 ho).2.tail hc⟩
  have hT' : ∀ o ∈ T', IsOverlap ℓ o ∧ ¬ coincident o := fun o ho => hT o (hsub o ho)
  have hnc : ∀ o ∈ (T' : Set (Overlap n)), ¬ coincident o := fun o ho => (hT' o ho).2
  have hcl' : ∀ o ∈ (T' : Set (Overlap n)), ∀ c, σ.IsChild β ℓ o c → c ∈ (T' : Set (Overlap n)) :=
    fun o ho c hc => hclosed o ho c hc
  obtain ⟨x, y, hxy⟩ := hS β ℓ hβP hℓ T' hown hT' hclosed
  rcases hxy with h0 | h1
  · by_cases he : x = y
    · subst he; exact (hT' _ h0).2 ⟨rfl, rfl⟩
    obtain ⟨m, i, k, hi, hk, hlet, hcnt⟩ := hP x y he
    exact σ.strongCoincidence_excludes_seam hℓ hβ (T' : Set (Overlap n)) hcl' hnc h0 m i k hi hk hlet hcnt
  · by_cases he : x = y
    · subst he; exact (hT' _ h1).2 ⟨rfl, by ring⟩
    obtain ⟨m, i, k, hi, hk, hlet, hcnt⟩ := hQ x y he
    exact σ.suffixCoincidence_excludes_rightSeam hℓ hβ (T' : Set (Overlap n)) hcl' hnc h1 m i k hi hk hlet hcnt

end Subst

/-- **The conjecture from the owned seam reduction.** -/
theorem pisotConjectureTrap_of_owned_seam_reduction
    (h : ∀ (n : ℕ) (σ : Subst n), σ.InvertiblePisot →
      (∀ β ℓ, IsPisotPoly σ.mat.charpoly β → σ.LengthVec β ℓ → σ.SeamHoldingOwned β ℓ) ∧
        σ.PrefixSC ∧ σ.SuffixSC) :
    PisotConjectureTrap :=
  fun n σ hσ => σ.not_hasRealTrap_of_owned_seam_reduction (h n σ hσ).1 (h n σ hσ).2.1 (h n σ hσ).2.2

end PisotSpec
