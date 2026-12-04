import Foundations.Substitutions.Dynamics.CoincidenceObstruction
import Foundations.RauzySubstitutionCombinatorics

/-!
# The swap seeds `(ab, ba)` carry the letter pairs of the strong coincidence condition

`strongCoincidence σ` quantifies over ALL pairs of letters `j₁ j₂` (no language condition).  The balanced-pair
state `([a, b], [b, a])` is the carrier of the letter pair `(a, b)`: if the letters `a, b` coincide at level `k`
(prefix or suffix form), the pair reaches a coincidence under `BalancedChild σ`.  The words `ab`, `ba` need not
occur in the language of `σ`; they are a device for the two letters.

Consequence: an unresolved swap seed refutes `strongCoincidence σ`.
-/

namespace Foundations.Substitutions.Dynamics.CoincidenceObstruction

open Foundations Foundations.WordSubstitution Foundations.Substitutions.Dynamics
  Foundations.Substitutions.Dynamics.BalancedEnumeration Foundations.Substitutions.Dynamics.TileAlignment

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem iterate_balanced (σ : Substitution A) {u v : List A} (h : ParikhEquivalent u v) :
    ∀ k, ParikhEquivalent ((WordSubstitution.substituteWord σ)^[k] u) ((WordSubstitution.substituteWord σ)^[k] v) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.substituteWord σ

/-- Components of the `k`-th iterate of an irreducible balanced pair are offspring of the pair. -/
theorem descend_of_irreducible (σ : Substitution A) (u v : List A) (hirr : reducePair u v = [(u, v)]) :
    ∀ k, ∀ c ∈ reducePair ((WordSubstitution.substituteWord σ)^[k] u) ((WordSubstitution.substituteWord σ)^[k] v),
      Relation.ReflTransGen (BalancedChild σ) (u, v) c := by
  have hbal0 : ParikhEquivalent u v :=
    reducePair_mem_parikhEquivalent u v (u, v) (by rw [hirr]; simp)
  have hit := iterate_balanced σ hbal0
  intro k
  induction k with
  | zero =>
    intro c hc
    simp only [Function.iterate_zero, id] at hc
    rw [hirr] at hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro c hc
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hc
    obtain ⟨h1, h2, h3⟩ := reducePair_spec _ _ (hit k)
    have himg := reducePair_image (WordSubstitution.substituteWord σ) (fun x y => WordSubstitution.substituteWord_append σ x y)
      (WordSubstitution.substituteWord_nil σ) (fun x y h => h.substituteWord σ) (reducePair ((WordSubstitution.substituteWord σ)^[k] u) ((WordSubstitution.substituteWord σ)^[k] v)) h3
    rw [h1, h2] at himg
    rw [himg] at hc
    obtain ⟨c0, hc0, hc'⟩ := List.mem_flatMap.1 hc
    exact (ih c0 hc0).tail hc'

theorem swap_irreducible {a b : A} (hab : a ≠ b) : reducePair [a, b] [b, a] = [([a, b], [b, a])] := by
  have h1 : ¬ (WordSubstitution.parikh [a] = WordSubstitution.parikh [b]) := by
    intro h
    have := congrFun h a
    simp [WordSubstitution.parikh, hab.symm] at this
  have h2 : WordSubstitution.parikh [a, b] = WordSubstitution.parikh [b, a] := by
    funext x
    exact ((List.Perm.swap a b []).count_eq x).symm
  simp [reducePair, reducePair.go, h1, h2]

theorem iterate_append (σ : Substitution A) (k : ℕ) :
    ∀ x y : List A, (WordSubstitution.substituteWord σ)^[k] (x ++ y) = (WordSubstitution.substituteWord σ)^[k] x ++ (WordSubstitution.substituteWord σ)^[k] y := by
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
    intro x y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      WordSubstitution.substituteWord_append, ih]

theorem coin_mem (x y X Y : List A) (i : A) (hb : ParikhEquivalent x y) :
    ([i], [i]) ∈ reducePair (x ++ i :: X) (y ++ i :: Y) := by
  rw [reducePair_append x y _ _ hb, reducePair_cons_cons]
  simp

/-- **A coinciding letter pair makes its swap seed reach a coincidence.** -/
theorem swap_reaches_of_letters_coincide (σ : Substitution A) {a b : A} (hab : a ≠ b)
    (h : ∃ k i p₁ p₂ s₁ s₂,
      WordSubstitution.substituteIterate σ k a = p₁ ++ [i] ++ s₁ ∧ WordSubstitution.substituteIterate σ k b = p₂ ++ [i] ++ s₂ ∧
      (WordSubstitution.parikh p₁ = WordSubstitution.parikh p₂ ∨ WordSubstitution.parikh s₁ = WordSubstitution.parikh s₂)) :
    ReachesCoincidence σ ([a, b], [b, a]) := by
  obtain ⟨k, i, p₁, p₂, s₁, s₂, h1, h2, hp⟩ := h
  rw [substituteIterate_eq_iterate] at h1 h2
  have hA : (WordSubstitution.substituteWord σ)^[k] [a] = p₁ ++ [i] ++ s₁ := h1
  have hB : (WordSubstitution.substituteWord σ)^[k] [b] = p₂ ++ [i] ++ s₂ := h2
  have hU : (WordSubstitution.substituteWord σ)^[k] [a, b] = (p₁ ++ [i] ++ s₁) ++ (p₂ ++ [i] ++ s₂) := by
    rw [show [a, b] = [a] ++ [b] from rfl, iterate_append, hA, hB]
  have hV : (WordSubstitution.substituteWord σ)^[k] [b, a] = (p₂ ++ [i] ++ s₂) ++ (p₁ ++ [i] ++ s₁) := by
    rw [show [b, a] = [b] ++ [a] from rfl, iterate_append, hA, hB]
  have hmem : ([i], [i]) ∈ reducePair ((WordSubstitution.substituteWord σ)^[k] [a, b]) ((WordSubstitution.substituteWord σ)^[k] [b, a]) := by
    rcases hp with hp | hp
    · have e1 : (WordSubstitution.substituteWord σ)^[k] [a, b] = p₁ ++ i :: (s₁ ++ (p₂ ++ [i] ++ s₂)) := by
        rw [hU]; simp
      have e2 : (WordSubstitution.substituteWord σ)^[k] [b, a] = p₂ ++ i :: (s₂ ++ (p₁ ++ [i] ++ s₁)) := by
        rw [hV]; simp
      rw [e1, e2]
      exact coin_mem _ _ _ _ _ hp
    · have e1 : (WordSubstitution.substituteWord σ)^[k] [a, b] = ((p₁ ++ [i] ++ s₁) ++ p₂) ++ ([i] ++ s₂) := by
        rw [hU]; simp
      have e2 : (WordSubstitution.substituteWord σ)^[k] [b, a] = ((p₂ ++ [i] ++ s₂) ++ p₁) ++ ([i] ++ s₁) := by
        rw [hV]; simp
      have h0 : ParikhEquivalent [a, b] [b, a] := by
        funext x
        exact ((List.Perm.swap a b []).count_eq x).symm
      have hbal := iterate_balanced σ h0 k
      rw [e1, e2] at hbal
      have hx : ParikhEquivalent ((p₁ ++ [i] ++ s₁) ++ p₂) ((p₂ ++ [i] ++ s₂) ++ p₁) := by
        funext x
        have h3 := congrFun hbal x
        have h4 := congrFun hp x
        simp only [WordSubstitution.parikh_append] at h3 h4 ⊢
        omega
      rw [e1, e2]
      exact coin_mem _ _ _ _ _ hx
  exact ⟨([i], [i]), descend_of_irreducible σ [a, b] [b, a] (swap_irreducible hab) k _ hmem, i, rfl⟩

/-- Strong coincidence forces every swap seed to reach a coincidence. -/
theorem swap_reaches_of_strongCoincidence (σ : Substitution A)
    (hSC : Foundations.RauzySubstitutionCombinatorics.strongCoincidence σ) {a b : A} (hab : a ≠ b) :
    ReachesCoincidence σ ([a, b], [b, a]) :=
  swap_reaches_of_letters_coincide σ hab (hSC a b)

/-- **An unresolved swap seed refutes strong coincidence.**  This is the link between the executable
balanced-pair classification (unresolved seed `(ab, ba)`) and the Lean strong coincidence condition. -/
theorem not_strongCoincidence_of_unresolved_swap (σ : Substitution A) {a b : A} (hab : a ≠ b)
    (h : ¬ ReachesCoincidence σ ([a, b], [b, a])) :
    ¬ Foundations.RauzySubstitutionCombinatorics.strongCoincidence σ :=
  fun hSC => h (swap_reaches_of_strongCoincidence σ hSC hab)

end Foundations.Substitutions.Dynamics.CoincidenceObstruction

#print axioms Foundations.Substitutions.Dynamics.CoincidenceObstruction.swap_reaches_of_letters_coincide

#print axioms Foundations.Substitutions.Dynamics.CoincidenceObstruction.not_strongCoincidence_of_unresolved_swap
