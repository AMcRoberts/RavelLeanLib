import Foundations.Substitutions.ReturnLatticeLanguage
import Foundations.Substitutions.AdjacencyCoboundary
import Foundations.Substitutions.Geometry.GammaLastChildDescent

/-!
# Full integral return lattice from original irreducibility and a closed source language

One literal source iterate supplies the finite adjacency graph. Its right-neighbour
and substitution-closure data are independent of any greedy/Parry presentation.
The conclusion is equality of INTEGRAL lattices, not merely rational full rank.
-/
namespace Foundations.Substitutions.IrreducibleReturnLattice

open Foundations.WordSubstitution Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.ReturnLatticeLanguage
open Foundations.Substitutions.AdjacencyCoboundary
open Foundations.FiniteAdelicCarrier.Executable

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A finite actual-source language closed under the supplied first-letter action. -/
structure LanguageCertificate (sigma : Substitution A) where
  root : A
  depth : ℕ
  first : A → A
  right : ∀ a, ∃ b, Adjacent (substituteIterate sigma depth root) a b
  inflate : ∀ a b, Adjacent (substituteIterate sigma depth root) a b →
    WordPath (Adjacent (substituteIterate sigma depth root)) (first a) (sigma a) (first b)

theorem return_separation (sigma : Substitution A) (C : LanguageCertificate sigma)
    (hirr : Irreducible (actionLin sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (actionLin sigma).charpoly = 0)
    (f : A → ℤ)
    (hf : ∀ (i j : ℕ) (hi : i < (substituteIterate sigma C.depth C.root).length)
      (hj : j < (substituteIterate sigma C.depth C.root).length),
      (substituteIterate sigma C.depth C.root)[i] =
        (substituteIterate sigma C.depth C.root)[j] →
      letterSum f ((substituteIterate sigma C.depth C.root).take i) =
        letterSum f ((substituteIterate sigma C.depth C.root).take j)) :
    ∀ a, f a = 0 := by
  let w := substituteIterate sigma C.depth C.root
  have hocc (a : A) : a ∈ w := by
    obtain ⟨b,i,hi,ha,hb⟩ := C.right a
    change i+1 < w.length at hi
    exact ha ▸ List.getElem_mem (by omega : i < w.length)
  let H : A → ℤ := fun a => letterSum f (w.take (w.idxOf a))
  have hp (a : A) (i : ℕ) (hi : i < w.length) (ha : w[i] = a) :
      letterSum f (w.take i) = H a := by
    exact hf i (w.idxOf a) hi (List.idxOf_lt_length_iff.mpr (hocc a))
      (ha.trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hocc a))).symm)
  have hc : Coboundary (Adjacent w) (fun a => (f a : ℚ)) (fun a => (H a : ℚ)) := by
    intro a b hab
    obtain ⟨i,hi,ha,hb⟩ := hab
    have hpre : w.take (i+1) = w.take i ++ [w[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hstep : letterSum f (w.take (i+1)) = letterSum f (w.take i) + f a := by
      rw [hpre, letterSum_append, letterSum_cons, letterSum_nil, add_zero, ha]
    rw [hp a i (by omega) ha, hp b (i+1) hi hb] at hstep
    have he : f a = H b-H a := by omega
    change (f a : ℚ) = (H b : ℚ) - (H a : ℚ)
    exact_mod_cast he
  have hz := no_coboundary_of_irreducible sigma C.first C.inflate C.right hirr beta hb hroot hc
  intro a
  have h : (f a : ℚ) = 0 := by simpa using congrFun hz a
  exact_mod_cast h

/-- No letter-specific adapter: the SAME theorem turns any checked finite source
language into the full return lattice under original characteristic irreducibility. -/
theorem returnLattice_eq_top (sigma : Substitution A) (C : LanguageCertificate sigma)
    (hirr : Irreducible (actionLin sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (actionLin sigma).charpoly = 0) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ := by
  apply returnLattice_eq_top_of_connected sigma C.root C.depth C.right
  exact connected_of_return_separation _ C.root C.right
    (return_separation sigma C hirr beta hb hroot)

/-! ## One executable certificate constructor for every source -/

def pathCheck (E : A → A → Prop) [DecidableRel E] (a : A) : List A → A → Bool
  | [], b => decide (a=b)
  | x::[], b => decide (x=a) && decide (E a b)
  | x::y::xs, b => decide (x=a) && (decide (E a y) && pathCheck E y (y::xs) b)

theorem pathCheck_iff (E : A → A → Prop) [DecidableRel E] (a b : A) (w : List A) :
    pathCheck E a w b = true ↔ WordPath E a w b := by
  induction w generalizing a with
  | nil =>
    simp only [pathCheck, decide_eq_true_eq]
    constructor
    · rintro rfl; exact WordPath.nil _
    · intro h; cases h; rfl
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl,hab⟩; exact WordPath.cons hab (WordPath.nil b)
      · intro h; cases h with
        | cons hab hrest => cases hrest; exact ⟨rfl,hab⟩
    | cons y ys =>
      simp only [pathCheck, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl,hay,ht⟩; exact WordPath.cons hay ((ih y).1 ht)
      · intro h; cases h with
        | cons hay hrest =>
          cases hrest with
          | cons hyz htail =>
            exact ⟨rfl,hay,(ih y).2 (WordPath.cons hyz htail)⟩

def sourceFirst (sigma : Substitution A) (hne : NonErasing sigma) (a : A) : A :=
  (sigma a).head (hne.image_ne_nil a)

def languageCheck (sigma : Substitution A) (hne : NonErasing sigma)
    (root : A) (depth : ℕ) : Bool :=
  let w := substituteIterate sigma depth root
  decide (∀ a, ∃ b, Adjacent w a b) &&
    decide (∀ a b, Adjacent w a b →
      pathCheck (Adjacent w) (sourceFirst sigma hne a) (sigma a) (sourceFirst sigma hne b) = true)

def LanguageCertificate.ofCheck (sigma : Substitution A) (hne : NonErasing sigma)
    (root : A) (depth : ℕ) (hc : languageCheck sigma hne root depth = true) :
    LanguageCertificate sigma where
  root := root
  depth := depth
  first := sourceFirst sigma hne
  right := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  inflate a b hab := (pathCheck_iff _ _ _ _).1
    ((of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2) a b hab)

/-- Bounded search uses only the actual source substitution, with the same check
and certificate format for every alphabet and every source shape. -/
def findLanguageDepth (sigma : Substitution A) (hne : NonErasing sigma) (root : A) :
    ℕ → Option ℕ
  | 0 => none
  | fuel+1 => if languageCheck sigma hne root fuel then some fuel
      else findLanguageDepth sigma hne root fuel

theorem findLanguageDepth_sound (sigma : Substitution A) (hne : NonErasing sigma)
    (root : A) (fuel d : ℕ) (hd : findLanguageDepth sigma hne root fuel = some d) :
    languageCheck sigma hne root d = true := by
  induction fuel with
  | zero => cases hd
  | succ fuel ih =>
    simp only [findLanguageDepth] at hd
    split_ifs at hd with hc
    · cases hd; exact hc
    · exact ih hd

theorem returnLattice_eq_top_of_check (sigma : Substitution A) (hne : NonErasing sigma)
    (root : A) (depth : ℕ) (hc : languageCheck sigma hne root depth = true)
    (hirr : Irreducible (actionLin sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (actionLin sigma).charpoly = 0) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ :=
  returnLattice_eq_top sigma (LanguageCertificate.ofCheck sigma hne root depth hc)
    hirr beta hb hroot

#print axioms returnLattice_eq_top_of_check

/-! ## Identification with the ORIGINAL incidence matrix -/

def originalMatrix (sigma : Substitution A) : Matrix A A ℚ :=
  (Foundations.WordSubstitution.incidenceMatrix sigma).map (Nat.castRingHom ℚ)

theorem action_matrix (sigma : Substitution A) :
    LinearMap.toMatrix' (actionLin sigma) = (originalMatrix sigma).transpose := by
  ext i j
  rw [LinearMap.toMatrix'_apply]
  change ((sigma i).map (Pi.single j (1:ℚ))).sum = ((sigma i).count j : ℚ)
  induction sigma i with
  | nil => simp
  | cons a w ih =>
    by_cases h : a=j
    · subst a; simp [Pi.single_apply, ih, add_comm]
    · simp [Pi.single_apply, h, Ne.symm h, ih]

theorem action_charpoly (sigma : Substitution A) :
    (actionLin sigma).charpoly = (originalMatrix sigma).charpoly := by
  calc
    _ = (Matrix.toLin' (LinearMap.toMatrix' (actionLin sigma))).charpoly := by
      rw [Matrix.toLin'_toMatrix']
    _ = (originalMatrix sigma).transpose.charpoly := by
      rw [Matrix.charpoly_toLin', action_matrix]
    _ = _ := Matrix.charpoly_transpose _

theorem returnLattice_eq_top_of_original_check (sigma : Substitution A)
    (hne : NonErasing sigma) (root : A) (depth : ℕ)
    (hc : languageCheck sigma hne root depth = true)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ := by
  apply returnLattice_eq_top_of_check sigma hne root depth hc
    (by rwa [action_charpoly]) beta hb
  rwa [action_charpoly]

/-- Direct production of the source pipeline's prefix-return field by one
uniform check on the supplied original substitution. -/
theorem prefixReturns_of_original_check (sigma : Substitution A)
    (hne : NonErasing sigma) (AT : AlphabetTable A) (root : A) (depth : ℕ)
    (hc : languageCheck sigma hne root depth = true)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    Foundations.Substitutions.Geometry.GammaLastChild.PrefixReturns sigma AT :=
  Foundations.Substitutions.Geometry.GammaLastChild.prefixReturns_of_top sigma AT
    (returnLattice_eq_top_of_original_check sigma hne root depth hc hirr beta hb hroot)

#print axioms returnLattice_eq_top_of_original_check
#print axioms prefixReturns_of_original_check

#print axioms returnLattice_eq_top
end Foundations.Substitutions.IrreducibleReturnLattice
