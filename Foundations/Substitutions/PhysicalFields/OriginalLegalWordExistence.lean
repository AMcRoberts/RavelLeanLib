import Mathlib
import Foundations.Substitutions.PhysicalFields.OriginalLegalWordSpace
import Foundations.Substitutions.PhysicalFields.OriginalWordExpansionGrowth

/-! A nonempty compact ORIGINAL legal word space constructed by actual
finite words and compact cylinder intersection. No given bi-infinite word,
cofinal history, inverse source map, or pure-point model is assumed. -/
namespace OriginalLegalWordExistence
open OriginalLegalWordSpace OriginalWordExpansionGrowth
open Foundations.WordSubstitution ActualSubstitutionTileBijection
open Foundations.Substitutions.Geometry.PhysicalWordRealization
open scoped Topology
variable {A : Type*} [Fintype A] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]

/-- Padding only supplies irrelevant exterior coordinates. Every tested
central coordinate is read from the actual finite source word. -/
def pad (a₀ : A) (w : List A) (R : ℕ) (i : ℤ) : A :=
  (w[(i+(R:ℤ)).toNat]?).getD a₀

theorem padded_central_block (a₀ : A) (w : List A) (R : ℕ) (hR : 2*R+1 ≤ w.length) :
    block (pad a₀ w R) (-(R:ℤ)) (2*R+1)=w.take (2*R+1) := by
  apply List.ext_getElem
  · simp only [block_length,List.length_take]
    omega
  · intro j hj₁ hj₂
    have hj : j < w.length := by simp only [List.length_take] at hj₂; omega
    have hi : (-(R:ℤ)+(j:ℤ)+(R:ℤ)).toNat=j := by omega
    simp only [block,List.getElem_map,List.getElem_range,pad,hi,
      List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_take]

def cylinder (sigma : A → List A) (R : ℕ) : Set (ℤ → A) :=
  {u | LegalWord sigma (block u (-(R:ℤ)) (2*R+1))}

theorem cylinder_closed (sigma : A → List A) (R : ℕ) : IsClosed (cylinder sigma R) :=
  (isClosed_discrete {w | LegalWord sigma w}).preimage (block_continuous (-(R:ℤ)) (2*R+1))

theorem cylinders_decrease (sigma : A → List A) (R : ℕ) : cylinder sigma (R+1) ⊆ cylinder sigma R := by
  intro u hu
  have hi := block_infix u (-((R+1:ℕ):ℤ)) (2*(R+1)+1) 1 (2*R+1) (by omega)
  have h := legalWord_infix sigma hi hu
  simpa [cylinder] using h

theorem cylinder_nonempty_of_long_words (sigma : A → List A) (a₀ : A)
    (hLong : ∀ N : ℕ, ∃ n a, N ≤ (substituteIterate sigma n a).length) (R : ℕ) :
    (cylinder sigma R).Nonempty := by
  obtain ⟨n,a,hn⟩ := hLong (2*R+1)
  refine ⟨pad a₀ (substituteIterate sigma n a) R,?_⟩
  change LegalWord sigma (block _ _ _)
  rw [padded_central_block a₀ _ R hn]
  exact ⟨n,a,(List.take_prefix _ _).isInfix⟩

/-- A SINGLE central-window limit supplies ALL finite source windows.
There is no independent subsequence choice for each word or radius. -/
theorem all_windows_of_central (sigma : A → List A) (u : ℤ → A)
    (hc : ∀ R : ℕ, u ∈ cylinder sigma R) : u ∈ legalLabels sigma := by
  intro i n
  let R : ℕ := i.natAbs+n+1
  let k : ℕ := (i+(R:ℤ)).toNat
  have hlow : -(i.natAbs:ℤ) ≤ i := by
    simpa only [Int.natAbs_neg,neg_neg] using neg_le_neg (show -i ≤ ((-i).natAbs:ℤ) from Int.le_natAbs)
  have hhigh : i ≤ (i.natAbs:ℤ) := Int.le_natAbs
  have hk : k+n ≤ 2*R+1 := by dsimp [k,R]; omega
  have hi : -(R:ℤ)+(k:ℤ)=i := by dsimp [k,R]; omega
  have hw := legalWord_infix sigma (block_infix u (-(R:ℤ)) (2*R+1) k n hk) (hc R)
  simpa only [hi] using hw

theorem legalSpace_nonempty_of_long_words (sigma : A → List A) (a₀ : A)
    (hLong : ∀ N : ℕ, ∃ n a, N ≤ (substituteIterate sigma n a).length) : Nonempty (Space sigma) := by
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (cylinder sigma) (cylinders_decrease sigma) (cylinder_nonempty_of_long_words sigma a₀ hLong)
    (cylinder_closed sigma 0).isCompact (cylinder_closed sigma)
  exact ⟨⟨u,all_windows_of_central sigma u (by simpa using hu)⟩⟩

/-- Aggregate existence from ORIGINAL physical expansion. Primitivity is
not needed for existence; it will be used for full-language recurrence. -/
theorem legalSpace_nonempty_of_expansion
    (sigma : A → List A) (ell : A → ℝ) (hell : ∀ a, 0 < ell a)
    (beta : ℝ) (hbeta : 1 < beta) (hlen : ∀ a, total ell (sigma a)=beta*ell a)
    (a₀ : A) : Nonempty (Space sigma) := by
  apply legalSpace_nonempty_of_long_words sigma a₀
  intro N
  obtain ⟨n,hn⟩ := iterate_lengths_unbounded sigma ell hell beta hbeta hlen a₀ N
  exact ⟨n,a₀,hn⟩

#print axioms padded_central_block
#print axioms cylinder_closed
#print axioms cylinders_decrease
#print axioms cylinder_nonempty_of_long_words
#print axioms all_windows_of_central
#print axioms legalSpace_nonempty_of_long_words
#print axioms legalSpace_nonempty_of_expansion
end OriginalLegalWordExistence
