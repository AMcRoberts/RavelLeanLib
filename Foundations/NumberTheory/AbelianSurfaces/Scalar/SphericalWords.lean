/- Ravel Project, various models
Finite comparison for fixed words and varying discrete observations. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.GramSelection
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Pairing

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix Topology
variable {G K n I J : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]
    [Fintype I] [DecidableEq I]

/-- The finite list needed for the algebra multiplication table and
the action of additional marked elements. -/
abbrev TestIndex (I J : Type) := (I × I) ⊕ (I × I × I) ⊕ (J × I)

def testWord (a : I → G) (u : J → G) : TestIndex I J → G
  | .inl (i,j) => a i * a j
  | .inr (.inl (i,j,k)) => a i * a j * a k
  | .inr (.inr (j,i)) => u j * a i

def testsAgree (ρ σ : G →* Matrix n n K) (a : I → G) (u : J → G) :=
  ∀ w, (ρ (testWord a u w)).trace = (σ (testWord a u w)).trace

def commonFrame (ρ σ : G →* Matrix n n K) (a : I → G) (u : J → G) :=
  ∃ P : (Matrix n n K)ˣ, (∀ i, σ (a i) * P.val = P.val * ρ (a i)) ∧
    ∀ j, σ (u j) * P.val = P.val * ρ (u j)

theorem tests_iff_frame [Nonempty n] (ρ σ : G →* Matrix n n K) (a : I → G) (u : J → G)
    (size : Fintype.card I = Fintype.card n * Fintype.card n)
    (full : (gram (ρ ∘ a)).det ≠ 0) : testsAgree ρ σ a u ↔ commonFrame ρ σ a u := by
  constructor
  · intro eq
    have pairs : gram (ρ ∘ a) = gram (σ ∘ a) := by
      ext i j
      simpa only [gram,of_apply,Function.comp_apply,testWord,map_mul]
        using eq (.inl (j,i))
    have triples (i j : I) : probes (ρ ∘ a) (ρ (a i) * ρ (a j)) =
        probes (σ ∘ a) (σ (a i) * σ (a j)) := by
      funext k
      simpa only [probes,Function.comp_apply,testWord,map_mul]
        using eq (.inr (.inl (i,j,k)))
    obtain ⟨P,base,read⟩ := one_frame _ _ size full pairs triples
    refine ⟨P,base,fun j => read _ _ ?_⟩
    funext i
    simpa only [probes,Function.comp_apply,testWord,map_mul]
      using eq (.inr (.inr (j,i)))
  · rintro ⟨P,base,extra⟩ w
    have mul (x y : G) (hx : σ x * P.val = P.val * ρ x) (hy : σ y * P.val = P.val * ρ y) :
        σ (x*y) * P.val = P.val * ρ (x*y) := by
      rw [map_mul,map_mul,Matrix.mul_assoc,hy,← Matrix.mul_assoc,hx,Matrix.mul_assoc]
    have inter : σ (testWord a u w) * P.val = P.val * ρ (testWord a u w) := by
      rcases w with (⟨i,j⟩|⟨i,j,k⟩|⟨j,i⟩)
      · exact mul _ _ (base i) (base j)
      · exact mul _ _ (mul _ _ (base i) (base j)) (base k)
      · exact mul _ _ (extra j) (base i)
    have eq : σ (testWord a u w) =
        P.val * ρ (testWord a u w) * (↑P⁻¹ : Matrix n n K) := by
      rw [← inter,Matrix.mul_assoc]; simp
    rw [eq,Matrix.trace_mul_cycle]
    simp

end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
