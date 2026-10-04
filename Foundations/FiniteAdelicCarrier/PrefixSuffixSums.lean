import Foundations.FiniteAdelicCarrier.PrefixSuffixCore

/-!
# Sums over the prefix–suffix edge table

The edges with a given parent `c` read off the word `σ c` letter by letter.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

open Foundations.WordSubstitution

variable {A : Type*}

theorem wordSteps_map_letter (parent : A) (pre w : List A) :
    (wordSteps parent pre w).map PrefixSuffixStep.letter = w := by
  induction w generalizing pre with
  | nil => rfl
  | cons a t ih => simp [wordSteps_cons, ih]

theorem substitutionSteps_filter_parent_map_letter [DecidableEq A] (alphabet : List A)
    (hnd : alphabet.Nodup) (σ : Substitution A) (c : A) (hc : c ∈ alphabet) :
    ((substitutionSteps alphabet σ).filter (fun e => decide (e.parent = c))).map
      PrefixSuffixStep.letter = σ c := by
  induction alphabet with
  | nil => exact absurd hc (by simp)
  | cons a t ih =>
    have hnd' : a ∉ t ∧ t.Nodup := List.nodup_cons.1 hnd
    simp only [substitutionSteps, List.flatMap_cons, List.filter_append, List.map_append]
    have hF : ∀ w (par : A) (pre : List A), (∀ e ∈ wordSteps par pre w, e.parent = par) := by
      intro w par pre e he; exact mem_wordSteps_parent par pre w he
    by_cases hac : a = c
    · subst hac
      have h1 : (wordSteps a [] (σ a)).filter (fun e => decide (e.parent = a)) =
          wordSteps a [] (σ a) := by
        apply List.filter_eq_self.2
        intro e he; simpa using hF _ _ _ e he
      have h2 : (t.flatMap (fun parent => wordSteps parent [] (σ parent))).filter
          (fun e => decide (e.parent = a)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro e he
        obtain ⟨par, hpar, he'⟩ := List.mem_flatMap.1 he
        have := hF _ _ _ e he'
        simp only [decide_eq_true_eq]
        rw [this]
        intro hpa
        exact hnd'.1 (hpa ▸ hpar)
      rw [h1, h2]
      simp [wordSteps_map_letter]
    · have h1 : (wordSteps a [] (σ a)).filter (fun e => decide (e.parent = c)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro e he
        simp only [decide_eq_true_eq]
        rw [hF _ _ _ e he]
        exact hac
      have hct : c ∈ t := by
        rcases List.mem_cons.1 hc with h | h
        · exact absurd h.symm hac
        · exact h
      rw [h1]
      exact ih hnd'.2 hct

theorem sum_fin_get {X : Type*} (L : List X) (F : X → ℝ) :
    ∑ i : Fin L.length, F (L.get i) = (L.map F).sum := by
  have : L.map F = List.ofFn (fun i : Fin L.length => F (L.get i)) := by
    apply List.ext_getElem <;> simp
  rw [this, List.sum_ofFn]

theorem sum_fin_filter {X : Type*} (L : List X) (g : X → Prop) [DecidablePred g] (f : X → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin L.length => g (L.get i)), f (L.get i) =
      ((L.filter (fun x => decide (g x))).map f).sum := by
  rw [Finset.sum_filter, sum_fin_get L (fun x => if g x then f x else 0)]
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases hg : g a
    · simp [List.filter_cons, hg, ih]
    · simp [List.filter_cons, hg, ih]

end FiniteAdelicCarrier.Executable
end Foundations
