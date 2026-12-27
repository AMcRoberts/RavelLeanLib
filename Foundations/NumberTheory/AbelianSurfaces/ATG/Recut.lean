import Foundations.NumberTheory.AbelianSurfaces.ATG.Exchange
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)

def atPrime (v : Good p bad) (w : List (Label p bad)) :=
  w.filter (fun i => decide (v = i.1))

def SameCuts (w u : List (Label p bad)) : Prop := ∀ v, atPrime v w = atPrime v u

theorem trace_head {i : Label p bad} {w u : List (Label p bad)}
    (eq : SameCuts (i::w) u) :
    ∃ l r, u = l ++ (i::r) ∧ (∀ j ∈ l, i.1 ≠ j.1) ∧ SameCuts w (l ++ r) := by
  have lead : atPrime i.1 u = i :: atPrime i.1 w := by
    rw [← eq i.1]
    simp [atPrime]
  have pick : ∃ l r, u = l ++ (i::r) ∧ (∀ j ∈ l, i.1 ≠ j.1) := by
    clear eq
    induction u with
    | nil => simp [atPrime] at lead
    | cons j u ih =>
      by_cases same : i.1 = j.1
      · simp [atPrime,same] at lead
        exact ⟨[],u,by rw [lead.1]; rfl,by simp⟩
      · have tail : atPrime i.1 u = i :: atPrime i.1 w := by simpa [atPrime,same] using lead
        obtain ⟨l,r,e,h⟩ := ih tail
        refine ⟨j::l,r,by rw [e]; rfl,?_⟩
        simpa using And.intro same h
  obtain ⟨l,r,e,h⟩ := pick
  refine ⟨l,r,e,h,fun v => ?_⟩
  have f := eq v
  rw [e] at f
  by_cases same : v = i.1
  · subst v
    have absent : atPrime i.1 l = [] := by
      simp only [atPrime,List.filter_eq_nil_iff]
      exact fun j hj => by simp [h j hj]
    unfold atPrime at *
    simp only [List.filter_append,absent,List.nil_append] at f ⊢
    simpa using f
  · simpa [atPrime,same] using f

theorem move_forward (i : Label p bad) (l r : List (Label p bad))
    (h : ∀ j ∈ l, i.1 ≠ j.1) :
    MatchRows K ((i :: (l ++ r)).map (heckeElement ℚ p bad))
      ((l ++ i::r).map (heckeElement ℚ p bad)) := by
  induction l with
  | nil => exact match_refl K _
  | cons j l ih =>
    simp only [List.cons_append,List.map_cons]
    exact match_trans K (exchange_suffix K _ _ _ (independent_conjugates i j (h j (by simp))))
      (match_cons K _ (ih (fun a ha => h a (List.mem_cons_of_mem _ ha))))

theorem recut (w u : List (Label p bad)) (eq : SameCuts w u) :
    MatchRows K (w.map (heckeElement ℚ p bad)) (u.map (heckeElement ℚ p bad)) := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => exact match_refl K _
    | cons j u =>
      have e := eq j.1
      simp [atPrime] at e
  | cons i w ih =>
    obtain ⟨l,r,rfl,h,e⟩ := trace_head eq
    exact match_trans K (match_cons K _ (ih _ e)) (move_forward K i l r h)

theorem recut_perm (w u : List (Label p bad)) (eq : SameCuts w u) : w.Perm u := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => exact .nil
    | cons j u =>
      have e := eq j.1
      simp [atPrime] at e
  | cons i w ih =>
    obtain ⟨l,r,rfl,_,e⟩ := trace_head eq
    exact ((ih _ e).cons i).trans List.perm_middle.symm

variable [∀ g, Fintype (Sheets K g)] in
/-- Recutting preserves every section, at every input. The result
uses the original level, without any integrality requirement. -/
theorem recut_operator (w u : List (Label p bad)) (eq : SameCuts w u) :
    actWord K w = actWord K u := by
  obtain ⟨E,h⟩ := recut K w u eq
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext z b
  rw [act_expansion,act_expansion]
  apply Fintype.sum_equiv E
  intro i
  obtain ⟨k,hk⟩ := h i
  change f.val z (b * endpoint K _ i) = f.val z (b * endpoint K _ (E i))
  rw [hk,← mul_assoc,f.property.2.1 z _ _ k.property]

variable [∀ g, Fintype (Sheets K g)] in
theorem independent_steps (i j : Label p bad) (ne : i.1 ≠ j.1) :
    Commute (sectionHecke K (heckeElement ℚ p bad i))
      (sectionHecke K (heckeElement ℚ p bad j)) := by
  have eq : SameCuts [i,j] [j,i] := by
    intro v
    by_cases e : v = i.1
    · subst v
      simp [atPrime,ne]
    · by_cases d : v = j.1 <;> simp [atPrime,e,d,Ne.symm ne]
  simpa [Commute,SemiconjBy,actWord] using recut_operator K _ _ eq

theorem recut_continuations (w u : List (Label p bad)) (eq : SameCuts w u) :
    let x := w.map (heckeElement ℚ p bad)
    let y := u.map (heckeElement ℚ p bad)
    ∃ E : History K x ≃ History K y,
      (∀ i, ∃ k : K, endpoint K x i = endpoint K y (E i) * k.val) ∧
      ∀ tail : List FiniteG, ∃ F : History K (x ++ tail) ≃ History K (y ++ tail), ∀ i,
        (split K y tail (F i)).1 = E (split K x tail i).1 ∧
        ∃ l : K, endpoint K (x ++ tail) i = endpoint K (y ++ tail) (F i) * l.val := by
  obtain ⟨E,h⟩ := recut K w u eq
  exact ⟨E,h,extend_matching K E h⟩
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

