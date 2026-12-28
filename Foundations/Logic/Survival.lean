/- Ravel Project
The axiom of survival, in its compatibilist form.

Finite carriers persisting through finitely branching levels is König's lemma,
a theorem. Survival in general is not: an Aronszajn tree has height ω₁ and
countable levels but no branch. The axiom therefore asks for a height at which
every pattern carried through all bounded stages survives the whole system.

Full determinacy is not asserted. It contradicts choice, which Lean keeps.
Determinacy is asserted only for the games an observer can define, the
projective ones. In the classical theory both halves follow from enough Woodin
cardinals, and each Woodin cardinal buys one more level `Pi n` below.

This file states the axiom as a proposition. It declares no `axiom`, so no
theorem depends on it unless it takes `SurvivalAxiom` as an argument. -/
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Instances.Nat

namespace Foundations.Logic.Survival
open Cardinal

universe u

/-! ### Survival of carriers -/

/-- Every inverse system of height `κ`, whose levels are nonempty and smaller
than `κ`, has a thread through every level. -/
def TreeSurvival (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Set.Iio κ.ord → Type u) (f : ∀ i j : Set.Iio κ.ord, i ≤ j → L j → L i),
    (∀ i, Nonempty (L i)) → (∀ i, Cardinal.mk (L i) < κ) →
    (∀ i x, f i i le_rfl x = x) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x, f i j hij (f j k hjk x) = f i k (hij.trans hjk) x) →
    ∃ b : ∀ i, L i, ∀ i j (h : i ≤ j), f i j h (b j) = b i

/-- An inaccessible height at which every carrier survives. -/
def IsWeaklyCompact (κ : Cardinal.{u}) : Prop :=
  κ.IsInaccessible ∧ TreeSurvival κ

/-! ### Games an observer can define -/

/-- Baire space: infinite plays of natural numbers. -/
abbrev Baire := ℕ → ℕ

/-- The moves made before move `n`. Player I moves at even times, player II at odd. -/
def run (σ τ : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => run σ τ n ++ [if n % 2 = 0 then σ (run σ τ n) else τ (run σ τ n)]

def play (σ τ : List ℕ → ℕ) : Baire :=
  fun n => if n % 2 = 0 then σ (run σ τ n) else τ (run σ τ n)

/-- One player has a winning strategy; player I wins the plays in `A`. -/
def Determined (A : Set Baire) : Prop :=
  (∃ σ, ∀ τ, play σ τ ∈ A) ∨ (∃ τ, ∀ σ, play σ τ ∉ A)

/-- Definable payoff sets: closed sets, closed under complement and continuous image. -/
inductive Projective : Set Baire → Prop
  | closed {A : Set Baire} : IsClosed A → Projective A
  | compl {A : Set Baire} : Projective A → Projective Aᶜ
  | image {A : Set Baire} (f : Baire → Baire) : Continuous f → Projective A →
      Projective (f '' A)

/-- The levels `Π¹ₙ`: closed sets, then complements of continuous images of the
previous level. -/
def Pi : ℕ → Set Baire → Prop
  | 0, A => IsClosed A
  | n+1, A => ∃ (B : Set Baire) (f : Baire → Baire), Continuous f ∧ Pi n B ∧ Aᶜ = f '' B

theorem pi_projective : ∀ (n : ℕ) (A : Set Baire), Pi n A → Projective A
  | 0, _, h => Projective.closed h
  | n+1, A, ⟨B, f, hf, hB, e⟩ => by
      have h : Projective Aᶜ := by
        rw [e]
        exact Projective.image f hf (pi_projective n B hB)
      rw [← compl_compl A]
      exact Projective.compl h

/-! ### The axiom -/

/-- Survival in the compatibilist form: some height carries every pattern
through, and every definable game is determined. Choice stays global. -/
structure SurvivalAxiom : Prop where
  survives : ∃ κ : Cardinal.{u}, IsWeaklyCompact κ
  definable : ∀ A : Set Baire, Projective A → Determined A

/-- Under survival, every level of the hierarchy is determined. -/
theorem SurvivalAxiom.level (S : SurvivalAxiom.{u}) (n : ℕ) (A : Set Baire) (h : Pi n A) :
    Determined A :=
  S.definable A (pi_projective n A h)

end Foundations.Logic.Survival

#print axioms Foundations.Logic.Survival.pi_projective
#print axioms Foundations.Logic.Survival.SurvivalAxiom.level
