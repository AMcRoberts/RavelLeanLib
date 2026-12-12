import Foundations.Substitutions.Geometry.ModelSubdivision
import Foundations.FiniteAdelicCarrier.PrefixSuffixSums

/-! # Presentations from an ordered prefix–suffix step table

Any self-replicating tiling whose edge set is the (indexed) prefix–suffix step table of a
substitution `σ` over an explicit alphabet, with `parent`/`letter` read from the steps and the
digit heights equal to the weight of the step's prefix, has a `Presentation`: the children of a
type-`c` supertile are the steps of parent `c` in their table order, which is the letter order of
`σ c`.  The matrix (through the weights) and the word order (through `σ`) are the only inputs. -/
namespace Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable Foundations.WordSubstitution

section steps

variable {A : Type*} [DecidableEq A]

theorem wordSteps_length (c : A) (acc w : List A) : (wordSteps c acc w).length = w.length := by
  induction w generalizing acc with
  | nil => rfl
  | cons a t ih => simp [wordSteps_cons, ih]

theorem wordSteps_getElem_pre (c : A) (w : List A) : ∀ (acc : List A) (k : ℕ)
    (hk : k < (wordSteps c acc w).length), ((wordSteps c acc w)[k]).pre = acc ++ w.take k := by
  induction w with
  | nil => intro acc k hk; simp [wordSteps] at hk
  | cons a t ih =>
    intro acc k hk
    cases k with
    | zero => simp [wordSteps_cons]
    | succ k =>
      simp only [wordSteps_cons, List.getElem_cons_succ]
      rw [ih (acc ++ [a]) k (by simpa [wordSteps_cons, wordSteps_length] using hk)]
      simp [List.append_assoc]

theorem substitutionSteps_filter_parent (alphabet : List A) (hnd : alphabet.Nodup)
    (σ : Substitution A) (c : A) (hc : c ∈ alphabet) :
    (substitutionSteps alphabet σ).filter (fun e => decide (e.parent = c)) =
      wordSteps c [] (σ c) := by
  induction alphabet with
  | nil => exact absurd hc (by simp)
  | cons a t ih =>
    have hnd' : a ∉ t ∧ t.Nodup := List.nodup_cons.1 hnd
    simp only [substitutionSteps, List.flatMap_cons, List.filter_append]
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
      rw [h1, h2]; simp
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
      rw [h1, List.nil_append]
      exact ih hnd'.2 hct

end steps

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [DecidableEq E] [AddCommGroup Q]

namespace SelfReplicatingTiling

/-- The indices of the steps with parent `c`, in table order, are the steps of `wordSteps c [] (σ c)`. -/
theorem stepIndices_map_get (alphabet : AlphabetTable B) (σ : Substitution B)
    (S : SelfReplicatingTiling T B (Fin (alphabet.steps σ).length) Q)
    (hpar : ∀ i, S.parent i = ((alphabet.steps σ).get i).parent) (c : B) :
    ((List.finRange (alphabet.steps σ).length).filter (fun i => decide (S.parent i = c))).map
        (alphabet.steps σ).get = wordSteps c [] (σ c) := by
  have h1 : (List.finRange (alphabet.steps σ).length).filter (fun i => decide (S.parent i = c)) =
      (List.finRange (alphabet.steps σ).length).filter
        (fun i => decide (((alphabet.steps σ).get i).parent = c)) :=
    List.filter_congr fun i _ => by simp [hpar]
  have h2 := List.filter_map (f := (alphabet.steps σ).get)
    (p := fun e : PrefixSuffixStep B => decide (e.parent = c))
    (l := List.finRange (alphabet.steps σ).length)
  rw [List.map_get_finRange] at h2
  rw [h1]
  exact h2.symm.trans (substitutionSteps_filter_parent alphabet.letters alphabet.nodup σ c
    (alphabet.complete c))

/-- **A presentation from an ordered step table.**  `S` is indexed by the steps of `σ`; its
parents and letters are read from the steps and the digit heights are the prefix weights. -/
noncomputable def stepPresentation (alphabet : AlphabetTable B) (σ : Substitution B)
    (S : SelfReplicatingTiling T B (Fin (alphabet.steps σ).length) Q)
    (hpar : ∀ i, S.parent i = ((alphabet.steps σ).get i).parent)
    (hlet : ∀ i, S.letter i = ((alphabet.steps σ).get i).letter)
    (hdq : ∀ i, S.v (S.dq i) = (((alphabet.steps σ).get i).pre.map S.w).sum) :
    S.Presentation where
  word c := (List.finRange (alphabet.steps σ).length).filter (fun i => decide (S.parent i = c))
  mem_word c e := by simp
  nodup c := (List.nodup_finRange _).filter _
  digit c k hk := by
    set W : List (Fin (alphabet.steps σ).length) :=
      (List.finRange (alphabet.steps σ).length).filter (fun i => decide (S.parent i = c)) with hW
    have hmap : W.map (alphabet.steps σ).get = wordSteps c [] (σ c) :=
      stepIndices_map_get alphabet σ S hpar c
    have hlen : W.length = (wordSteps c [] (σ c)).length := by rw [← hmap]; simp
    have hk' : k < (wordSteps c [] (σ c)).length := hlen ▸ hk
    have hget : (alphabet.steps σ).get (W[k]) = (wordSteps c [] (σ c))[k] := by
      have := List.getElem_of_eq hmap (by simpa using hk)
      simpa using this
    have hlett : (W.take k).map S.letter = (σ c).take k := by
      have h3 : (W.take k).map S.letter =
          ((W.take k).map (alphabet.steps σ).get).map PrefixSuffixStep.letter := by
        rw [List.map_map]; exact List.map_congr_left (fun i _ => hlet i)
      rw [h3, List.map_take, hmap, List.map_take, wordSteps_map_letter]
    calc S.v (S.dq (W[k])) = ((((alphabet.steps σ).get W[k]).pre).map S.w).sum := hdq _
      _ = (((σ c).take k).map S.w).sum := by
          rw [hget, wordSteps_getElem_pre c (σ c) [] k hk', List.nil_append]
      _ = (((W.take k).map fun e => S.w (S.letter e))).sum := by
          rw [← hlett, List.map_map]; rfl

/-- The substitution read from a step presentation is the original substitution. -/
theorem stepPresentation_subst (alphabet : AlphabetTable B) (σ : Substitution B)
    (S : SelfReplicatingTiling T B (Fin (alphabet.steps σ).length) Q)
    (hpar : ∀ i, S.parent i = ((alphabet.steps σ).get i).parent)
    (hlet : ∀ i, S.letter i = ((alphabet.steps σ).get i).letter)
    (hdq : ∀ i, S.v (S.dq i) = (((alphabet.steps σ).get i).pre.map S.w).sum) (c : B) :
    (S.stepPresentation alphabet σ hpar hlet hdq).subst c = σ c := by
  change ((List.finRange (alphabet.steps σ).length).filter
      (fun i => decide (S.parent i = c))).map S.letter = σ c
  have h3 : ((List.finRange (alphabet.steps σ).length).filter
      (fun i => decide (S.parent i = c))).map S.letter =
      (((List.finRange (alphabet.steps σ).length).filter
        (fun i => decide (S.parent i = c))).map (alphabet.steps σ).get).map
          PrefixSuffixStep.letter := by
    rw [List.map_map]; exact List.map_congr_left (fun i _ => hlet i)
  rw [h3, stepIndices_map_get alphabet σ S hpar c, wordSteps_map_letter]

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
