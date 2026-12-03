import Foundations.Substitutions.Dynamics.TileSubstitution
import Foundations.Substitutions.Dynamics.BalancedPair

/-!
# `reducePair` components partition the row and carry equal tile length

For a Parikh-balanced pair `(U, V)`, the earliest-cut decomposition `reducePair U V` is a list of
components whose first words concatenate to `U` and whose second words concatenate to `V`, each
component Parikh-balanced.  Combined with the splitting lemma `cnt_split`, the alignment count of
`(U, V)` is the sum of the alignment counts of the components, and combined with `cnt_substituted`
this gives the exact counting identity behind the neighbor/face intertwining:

  `Σ_{c ∈ reducePair (σu) (σv)} cnt c κ = Σ_{overlapping parents (s,t)} cnt (children s) (children t) κ`.
-/

namespace Foundations.Substitutions.Dynamics.TileAlignment

open Classical Foundations.WordSubstitution Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem wsum_eq_of_parikh (W : A → ℝ) {u v : List A} (h : ParikhEquivalent u v) :
    wsum W u = wsum W v := by
  have hperm : u.Perm v := List.perm_iff_count.mpr (fun a => congrFun h a)
  exact (hperm.map W).sum_eq

/-! ### the structure of `reducePair.go` -/

/-- Invariant of the running accumulators: either empty, or nonempty and unbalanced. -/
def CurOk (curU curV : List A) : Prop :=
  (curU = [] ∧ curV = []) ∨ (curU ≠ [] ∧ parikh curU ≠ parikh curV)

theorem go_spec :
    ∀ (us vs curU curV : List A) (acc : List (List A × List A)),
      us.length = vs.length → CurOk curU curV →
      ParikhEquivalent (curU ++ us) (curV ++ vs) →
      (∀ c ∈ acc, ParikhEquivalent c.1 c.2) →
      ((reducePair.go us vs curU curV acc).map Prod.fst).flatten =
          (acc.reverse.map Prod.fst).flatten ++ curU ++ us ∧
        ((reducePair.go us vs curU curV acc).map Prod.snd).flatten =
          (acc.reverse.map Prod.snd).flatten ++ curV ++ vs ∧
        ∀ c ∈ reducePair.go us vs curU curV acc, ParikhEquivalent c.1 c.2 := by
  intro us
  induction us with
  | nil =>
    intro vs curU curV acc hl hcur hbal hacc
    have hvs : vs = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst hvs
    have hcn : curU = [] ∧ curV = [] := by
      rcases hcur with h | ⟨_, hne⟩
      · exact h
      · exfalso; apply hne; simpa [ParikhEquivalent] using hbal
    obtain ⟨rfl, rfl⟩ := hcn
    refine ⟨by simp [reducePair.go], by simp [reducePair.go], ?_⟩
    intro c hc
    simp only [reducePair.go, List.mem_reverse] at hc
    exact hacc c hc
  | cons a us ih =>
    intro vs curU curV acc hl hcur hbal hacc
    cases vs with
    | nil => simp at hl
    | cons b vs =>
      have hl' : us.length = vs.length := by simpa using hl
      simp only [reducePair.go]
      by_cases hp : parikh (curU ++ [a]) = parikh (curV ++ [b])
      · rw [if_pos hp]
        have hbal' : ParikhEquivalent ([] ++ us) ([] ++ vs) := by
          unfold ParikhEquivalent at hbal ⊢
          have h1 : parikh (curU ++ a :: us) = parikh (curU ++ [a]) + parikh us := by
            have e : curU ++ a :: us = (curU ++ [a]) ++ us := by simp
            funext x
            simp only [parikh, Pi.add_apply]
            rw [e, List.count_append]
          have h2 : parikh (curV ++ b :: vs) = parikh (curV ++ [b]) + parikh vs := by
            have e : curV ++ b :: vs = (curV ++ [b]) ++ vs := by simp
            funext x
            simp only [parikh, Pi.add_apply]
            rw [e, List.count_append]
          rw [h1, h2, hp] at hbal
          funext x
          have := congrFun hbal x
          simp only [Pi.add_apply] at this
          simpa using Nat.add_left_cancel this
        obtain ⟨e1, e2, e3⟩ := ih vs [] [] ((curU ++ [a], curV ++ [b]) :: acc) hl' (Or.inl ⟨rfl, rfl⟩)
          hbal' (by
            intro c hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact hp
            · exact hacc c hc)
        refine ⟨?_, ?_, e3⟩
        · rw [e1]; simp
        · rw [e2]; simp
      · rw [if_neg hp]
        obtain ⟨e1, e2, e3⟩ := ih vs (curU ++ [a]) (curV ++ [b]) acc hl'
          (Or.inr ⟨by simp, hp⟩)
          (by simpa [ParikhEquivalent] using hbal) hacc
        refine ⟨?_, ?_, e3⟩
        · rw [e1]; simp
        · rw [e2]; simp

theorem reducePair_spec (U V : List A) (hbal : ParikhEquivalent U V) :
    ((reducePair U V).map Prod.fst).flatten = U ∧ ((reducePair U V).map Prod.snd).flatten = V ∧
      ∀ c ∈ reducePair U V, ParikhEquivalent c.1 c.2 := by
  have hl : U.length = V.length := by
    have hperm : U.Perm V := List.perm_iff_count.mpr (fun a => congrFun hbal a)
    exact hperm.length_eq
  have := go_spec U V [] [] [] hl (Or.inl ⟨rfl, rfl⟩) (by simpa using hbal) (by simp)
  simpa [reducePair] using this

/-! ### counting over components -/

theorem cnt_components (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (d : ℝ) (b b' : A) :
    ∀ (L : List (List A × List A)), (∀ c ∈ L, ParikhEquivalent c.1 c.2) →
      cnt W (tilesFrom W 0 (L.map Prod.fst).flatten) (tilesFrom W 0 (L.map Prod.snd).flatten) d b b' =
        (L.map fun c => cnt W (tilesFrom W 0 c.1) (tilesFrom W 0 c.2) d b b').sum := by
  intro L
  induction L with
  | nil => intro _; simp [tilesFrom, cnt]
  | cons c L ih =>
    intro hL
    have hc := hL c (List.mem_cons_self ..)
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    rw [cnt_split W hW c.1 _ c.2 _ (wsum_eq_of_parikh W hc), ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]

/-- **The counting identity.**  For a balanced pair `(u, v)` and a substitution expanding tile
length by `lam > 0`, the alignments of class `(d,b,b')` in the components of `reducePair (σu) (σv)`
are counted by the child pairs of the overlapping parent alignments of `(u, v)`. -/
theorem components_eq_parents (W : A → ℝ) (hW : ∀ a, 0 ≤ W a) (σ : A → List A) (lam : ℝ)
    (hlam : 0 < lam) (hexp : ∀ a, wsum W (σ a) = lam * W a) (u v : List A)
    (hbal : ParikhEquivalent (u.flatMap σ) (v.flatMap σ)) (d : ℝ) (b b' : A) :
    ((reducePair (u.flatMap σ) (v.flatMap σ)).map fun c =>
        cnt W (tilesFrom W 0 c.1) (tilesFrom W 0 c.2) d b b').sum =
      ((tilesFrom W 0 u).map fun s => ((tilesFrom W 0 v).map fun t =>
        if ov W s t then cnt W (children W σ lam s) (children W σ lam t) d b b' else 0).sum).sum := by
  obtain ⟨h1, h2, h3⟩ := reducePair_spec _ _ hbal
  rw [← cnt_components W hW d b b' _ h3, h1, h2, cnt_substituted W hW σ lam hlam hexp]

end Foundations.Substitutions.Dynamics.TileAlignment

#print axioms Foundations.Substitutions.Dynamics.TileAlignment.components_eq_parents
