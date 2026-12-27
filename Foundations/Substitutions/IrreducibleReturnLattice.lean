import Foundations.Substitutions.ReturnLatticeLanguage
import Foundations.Substitutions.AdjacencyCoboundary
import Foundations.Substitutions.Geometry.GammaLastChildDescent

/-!
# Full integral return lattice from an aperiodic original matrix and a closed source language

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

/-- **Every certified source.** An integral letter weight whose prefix sums agree at equal
letters of the certificate word is an adjacency coboundary there, hence PERIODIC under
the inflation action, with the period of the certificate's first-letter map. No spectral
hypothesis; `return_separation` is the case of no periodic vectors. -/
theorem return_separation_periodic (sigma : Substitution A) (C : LanguageCertificate sigma)
    {r s : ℕ} (heq : C.first^[r] = C.first^[s]) (f : A → ℤ)
    (hf : ∀ (i j : ℕ) (hi : i < (substituteIterate sigma C.depth C.root).length)
      (hj : j < (substituteIterate sigma C.depth C.root).length),
      (substituteIterate sigma C.depth C.root)[i] =
        (substituteIterate sigma C.depth C.root)[j] →
      letterSum f ((substituteIterate sigma C.depth C.root).take i) =
        letterSum f ((substituteIterate sigma C.depth C.root).take j)) :
    (action sigma)^[r] f = (action sigma)^[s] f := by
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
  have hc : Coboundary (Adjacent w) f H := by
    intro a b hab
    obtain ⟨i,hi,ha,hb⟩ := hab
    have hpre : w.take (i+1) = w.take i ++ [w[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hstep : letterSum f (w.take (i+1)) = letterSum f (w.take i) + f a := by
      rw [hpre, letterSum_append, letterSum_cons, letterSum_nil, add_zero, ha]
    rw [hp a i (by omega) ha, hp b (i+1) hi hb] at hstep
    omega
  exact coboundary_periodic_of_first sigma C.first C.inflate C.right heq hc

theorem return_separation (sigma : Substitution A) (C : LanguageCertificate sigma)
    (aper : NoPeriodicVector (actionLin sigma))
    (f : A → ℤ)
    (hf : ∀ (i j : ℕ) (hi : i < (substituteIterate sigma C.depth C.root).length)
      (hj : j < (substituteIterate sigma C.depth C.root).length),
      (substituteIterate sigma C.depth C.root)[i] =
        (substituteIterate sigma C.depth C.root)[j] →
      letterSum f ((substituteIterate sigma C.depth C.root).take i) =
        letterSum f ((substituteIterate sigma C.depth C.root).take j)) :
    ∀ a, f a = 0 := by
  obtain ⟨r, s, hrs, heq⟩ := finite_map_repeats C.first
  have per := return_separation_periodic sigma C heq f hf
  let φ : ℤ →+ ℚ := Int.castAddHom ℚ
  have hz : (φ ∘ f) = 0 := by
    apply aper (φ ∘ f) r s hrs
    simp only [Module.End.pow_apply]
    change (action sigma)^[r] (φ ∘ f) = (action sigma)^[s] (φ ∘ f)
    rw [action_iterate_comp_hom, action_iterate_comp_hom, per]
  intro a
  have h : (f a : ℚ) = 0 := by simpa [φ] using congrFun hz a
  exact_mod_cast h

/-! ## Every source, no spectral hypothesis: the return lattice absorbs `Mʳ - Mˢ` -/

open Foundations.Substitutions.Dynamics.CoincidenceWitness
open scoped Matrix

theorem wordVector_eq_list_sum (u : List A) :
    wordVector u = (u.map basisVector).sum := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [show b :: u = [b] ++ u from rfl, wordVector_append, wordVector_singleton, ih]
    simp

/-- **Every certified source.**  Modulo the return lattice the letter classes are an
adjacency coboundary of the certificate word (equal letters sit at equal classes, one
letter is one step). The substitution inflates coboundaries, so a period
`first^[r] = first^[s]` of the certificate's first-letter map gives
`Mʳ v - Mˢ v ∈ returnLattice σ` for EVERY lattice vector `v`. No irreducibility,
aperiodicity, invertibility or Pisot property enters; `returnLattice_eq_top` is the case
in which in addition no vector is eventually periodic. -/
theorem pow_sub_pow_mem_returnLattice (sigma : Substitution A) (C : LanguageCertificate sigma)
    {r s : ℕ} (heq : C.first^[r] = C.first^[s]) (v : A → ℤ) :
    ((incidenceMatrixInt sigma)^r) *ᵥ v - ((incidenceMatrixInt sigma)^s) *ᵥ v ∈
      SubstitutionRecurrence.returnLattice sigma := by
  classical
  set w := substituteIterate sigma C.depth C.root with hw
  set L := SubstitutionRecurrence.returnLattice sigma with hL
  set M := incidenceMatrixInt sigma with hM
  let π : (A → ℤ) →+ (A → ℤ) ⧸ L := QuotientAddGroup.mk' L
  let Φ : ℕ → (A → ℤ) ⧸ L := fun i => π ((wordStrand w).vertex i)
  have hsame : ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length), w[i] = w[j] → Φ i = Φ j := by
    intro i j hi hj hij
    have hmem : (wordStrand w).vertex j - (wordStrand w).vertex i ∈ L :=
      witness_mem_returnLattice
        { root := C.root, depth := C.depth, left := i, right := j, left_lt := hi,
          right_lt := hj, sameLabel := hij, vector := rfl }
    have h0 : π ((wordStrand w).vertex j - (wordStrand w).vertex i) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 hmem
    have : Φ j - Φ i = 0 := by simpa [Φ, map_sub] using h0
    exact (sub_eq_zero.1 this).symm
  have hstep : ∀ (i : ℕ) (h : i + 1 < w.length),
      Φ (i + 1) = Φ i + π (basisVector (w[i]'(Nat.lt_of_succ_lt h))) := by
    intro i h
    have := (wordStrand w).vertex_succ_sub_vertex i (Nat.lt_of_succ_lt h)
    have h2 : (wordStrand w).vertex (i + 1) =
        (wordStrand w).vertex i + basisVector (w[i]'(Nat.lt_of_succ_lt h)) :=
      sub_eq_iff_eq_add'.1 this
    simp only [Φ, h2, map_add]
  have hocc : ∀ a, ∃ (i : ℕ) (hi : i < w.length), w[i] = a := by
    intro a
    obtain ⟨b, i, h, ha, _⟩ := C.right a
    exact ⟨i, Nat.lt_of_succ_lt h, ha⟩
  choose idx hidx hidxa using hocc
  let ψ : A → (A → ℤ) ⧸ L := fun a => Φ (idx a)
  let f : A → (A → ℤ) ⧸ L := fun a => π (basisVector a)
  have cob : Coboundary (Adjacent w) f ψ := by
    intro a b hab
    obtain ⟨i, h, ha, hb⟩ := hab
    have e1 : ψ b = Φ (i+1) := hsame (idx b) (i+1) (hidx b) h ((hidxa b).trans hb.symm)
    have e2 : ψ a = Φ i := hsame (idx a) i (hidx a) (Nat.lt_of_succ_lt h) ((hidxa a).trans ha.symm)
    have key : π (basisVector (w[i]'(Nat.lt_of_succ_lt h))) = Φ (i+1) - Φ i :=
      eq_sub_of_add_eq' (hstep i h).symm
    show π (basisVector a) = ψ b - ψ a
    calc π (basisVector a) = π (basisVector (w[i]'(Nat.lt_of_succ_lt h))) := by rw [ha]
      _ = Φ (i+1) - Φ i := key
      _ = ψ b - ψ a := by rw [e1, e2]
  have per := coboundary_periodic_of_first sigma C.first C.inflate C.right heq cob
  have sum_e : ∀ (k : ℕ) (u : List A),
      (u.map fun b => π ((M^k) *ᵥ basisVector b)).sum = π ((M^k) *ᵥ wordVector u) := by
    intro k u
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [List.map_cons, List.sum_cons, ih, show b :: u = [b] ++ u from rfl,
        wordVector_append, wordVector_singleton, Matrix.mulVec_add, map_add]
  have image : ∀ a, wordVector (sigma a) = M *ᵥ basisVector a := by
    intro a
    have := wordVector_substituteWord sigma [a]
    simpa [substituteWord] using this
  have iter : ∀ (k : ℕ) (a : A), (action sigma)^[k] f a = π ((M^k) *ᵥ basisVector a) := by
    intro k
    induction k with
    | zero => intro a; simp [f]
    | succ k ih =>
      intro a
      rw [Function.iterate_succ_apply']
      change (((sigma a).map ((action sigma)^[k] f)).sum) = _
      rw [show ((action sigma)^[k] f) = fun b => π ((M^k) *ᵥ basisVector b) from funext ih,
        sum_e, image, Matrix.mulVec_mulVec, ← pow_succ]
  have onBasis : ∀ a, π ((M^r) *ᵥ basisVector a) = π ((M^s) *ᵥ basisVector a) := fun a => by
    rw [← iter r a, ← iter s a, per]
  let g : ℕ → (A → ℤ) →+ (A → ℤ) ⧸ L := fun k => π.comp (Matrix.mulVecLin (M^k)).toAddMonoidHom
  have ext : g r = g s := by
    apply AddMonoidHom.functions_ext
    intro a x
    have single : (Pi.single a x : A → ℤ) = x • basisVector a := by
      funext b
      by_cases e : b = a
      · subst e; simp [basisVector]
      · simp [basisVector, Pi.single_apply, e]
    simp only [g, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      Matrix.mulVecLin_apply, single, Matrix.mulVec_smul, map_zsmul, onBasis]
  have hv : π ((M^r) *ᵥ v) = π ((M^s) *ᵥ v) := by
    have := DFunLike.congr_fun ext v
    simpa [g] using this
  exact (QuotientAddGroup.eq_iff_sub_mem).1 hv

/-- The exponents exist for every certified source: the first-letter map of a finite
alphabet repeats. -/
theorem exists_pow_sub_pow_mem_returnLattice (sigma : Substitution A)
    (C : LanguageCertificate sigma) :
    ∃ r s : ℕ, r < s ∧ ∀ v : A → ℤ,
      ((incidenceMatrixInt sigma)^r) *ᵥ v - ((incidenceMatrixInt sigma)^s) *ᵥ v ∈
        SubstitutionRecurrence.returnLattice sigma := by
  obtain ⟨r, s, hrs, heq⟩ := finite_map_repeats C.first
  exact ⟨r, s, hrs, pow_sub_pow_mem_returnLattice sigma C heq⟩

/-- No letter-specific adapter: the SAME theorem turns any checked finite source
language into the full return lattice when no vector is eventually periodic. -/
theorem returnLattice_eq_top (sigma : Substitution A) (C : LanguageCertificate sigma)
    (aper : NoPeriodicVector (actionLin sigma)) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ := by
  apply returnLattice_eq_top_of_connected sigma C.root C.depth C.right
  exact connected_of_return_separation _ C.root C.right
    (return_separation sigma C aper)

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
    (aper : NoPeriodicVector (actionLin sigma)) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ :=
  returnLattice_eq_top sigma (LanguageCertificate.ofCheck sigma hne root depth hc)
    aper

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

/-- The ORIGINAL incidence matrix has no eigenvalue `0` and no root-of-unity eigenvalue:
its characteristic polynomial is coprime to every `Xˢ - Xʳ`. -/
def OriginalAperiodic (sigma : Substitution A) : Prop :=
  ∀ r s : ℕ, r < s →
    IsCoprime (originalMatrix sigma).charpoly (Polynomial.X ^ s - Polynomial.X ^ r)

theorem OriginalAperiodic.action {sigma : Substitution A} (h : OriginalAperiodic sigma) :
    NoPeriodicVector (actionLin sigma) :=
  noPeriodicVector_of_coprime _ fun r s hrs => by rw [action_charpoly]; exact h r s hrs

/-- Irreducibility with a real root `> 1` is one way to be aperiodic. -/
theorem originalAperiodic_of_irreducible (sigma : Substitution A)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    OriginalAperiodic sigma :=
  coprime_of_irreducible_expanding _ hirr beta hb hroot

theorem returnLattice_eq_top_of_original_check (sigma : Substitution A)
    (hne : NonErasing sigma) (root : A) (depth : ℕ)
    (hc : languageCheck sigma hne root depth = true)
    (aper : OriginalAperiodic sigma) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ :=
  returnLattice_eq_top_of_check sigma hne root depth hc aper.action

/-- Direct production of the source pipeline's prefix-return field by one
uniform check on the supplied original substitution. -/
theorem prefixReturns_of_original_check (sigma : Substitution A)
    (hne : NonErasing sigma) (AT : AlphabetTable A) (root : A) (depth : ℕ)
    (hc : languageCheck sigma hne root depth = true)
    (aper : OriginalAperiodic sigma) :
    Foundations.Substitutions.Geometry.GammaLastChild.PrefixReturns sigma AT :=
  Foundations.Substitutions.Geometry.GammaLastChild.prefixReturns_of_top sigma AT
    (returnLattice_eq_top_of_original_check sigma hne root depth hc aper)

#print axioms returnLattice_eq_top_of_original_check
#print axioms prefixReturns_of_original_check

#print axioms returnLattice_eq_top
#print axioms pow_sub_pow_mem_returnLattice
end Foundations.Substitutions.IrreducibleReturnLattice
