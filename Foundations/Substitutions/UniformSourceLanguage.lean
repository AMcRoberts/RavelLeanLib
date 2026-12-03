import Foundations.Substitutions.IrreducibleReturnLattice
import Foundations.WordSubstitution.FiniteSubstitution

/-!
# Uniform source-language certificate production

A single finite positive-block certificate of the supplied substitution is used
for every source. No source-family conversion or common first letter is needed.
-/
namespace Foundations.Substitutions.UniformSourceLanguage

open Foundations.WordSubstitution Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.ReturnLatticeLanguage
open Foundations.Substitutions.AdjacencyCoboundary
open Foundations.Substitutions.IrreducibleReturnLattice
open Foundations.FiniteAdelicCarrier.Executable

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Finite primitivity/growth data, checked on the actual substitution words. -/
structure PositiveBlock (sigma : Substitution A) where
  exponent : ℕ
  contains : ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate sigma exponent a
  length_two : ∀ a, 2 ≤ (Foundations.WordSubstitution.substituteIterate sigma exponent a).length

def LegalPair (sigma : Substitution A) (a b : A) : Prop :=
  ∃ depth root, Adjacent (Foundations.WordSubstitution.substituteIterate sigma depth root) a b

lemma iterate_nonempty (sigma : Substitution A) (hne : NonErasing sigma) (n : ℕ) (a : A) :
    Foundations.WordSubstitution.substituteIterate sigma n a ≠ [] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Foundations.WordSubstitution.substituteIterate_succ]
    exact Foundations.substituteWord_ne_nil_of_ne_nil sigma
      (fun a => hne.image_ne_nil a) ih

lemma occurs_later (sigma : Substitution A) (hne : NonErasing sigma) (B : PositiveBlock sigma)
    (n : ℕ) (hn : B.exponent ≤ n) (a b : A) : b ∈ Foundations.WordSubstitution.substituteIterate sigma n a := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hn
  have hne' := iterate_nonempty sigma hne r a
  obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil hne'
  rw [hr, Nat.add_comm B.exponent r, iterate_add, hc]
  apply List.mem_flatMap.mpr
  exact ⟨c, by simp, B.contains c b⟩

lemma legalPair_of_factor (sigma : Substitution A) {depth : ℕ} {root a b : A}
    (hf : Factor [a,b] (Foundations.WordSubstitution.substituteIterate sigma depth root)) : LegalPair sigma a b :=
  ⟨depth,root,adjacent_of_factor hf⟩

lemma legalPair_right (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root a : A) : ∃ b, LegalPair sigma a b := by
  obtain ⟨c,cs,hcs⟩ := List.exists_cons_of_ne_nil (iterate_nonempty sigma hne B.exponent root)
  have hcsne : cs ≠ [] := by
    have hlen := B.length_two root
    rw [hcs] at hlen
    intro hz; subst cs; simp at hlen
  have htau : NonErasing (Foundations.WordSubstitution.substituteIterate sigma B.exponent) :=
    ⟨fun x => iterate_nonempty sigma hne B.exponent x⟩
  have hv : Foundations.WordSubstitution.substituteWord (Foundations.WordSubstitution.substituteIterate sigma B.exponent) cs ≠ [] := by
    apply Foundations.substituteWord_ne_nil_of_ne_nil _ (fun x => htau.image_ne_nil x) hcsne
  obtain ⟨b,hb⟩ := right_factor_of_mem_append (B.contains c a) hv
  refine ⟨b, legalPair_of_factor sigma (depth := B.exponent+B.exponent) (root := root) ?_⟩
  rw [iterate_add sigma B.exponent B.exponent root, hcs]
  simpa [Foundations.WordSubstitution.substituteWord] using hb

lemma path_mono {E F : A → A → Prop} (h : ∀ a b, E a b → F a b)
    {a b : A} {w : List A} (hp : WordPath E a w b) : WordPath F a w b := by
  induction hp with
  | nil a => exact WordPath.nil a
  | cons hab _ ih => exact WordPath.cons (h _ _ hab) ih

lemma path_of_word {E : A → A → Prop} (w : List A) (a b : A)
    (hhead : w.head? = some a)
    (hp : ∀ x y, Adjacent (w++[b]) x y → E x y) : WordPath E a w b := by
  induction w generalizing a with
  | nil => simp at hhead
  | cons x xs ih =>
    have hx : x=a := by simpa using hhead
    subst x
    cases xs with
    | nil =>
      exact WordPath.cons (hp a b ⟨0, by simp, by simp, by simp⟩) (WordPath.nil b)
    | cons y ys =>
      apply WordPath.cons (hp a y ⟨0, by simp, by simp, by simp⟩)
      apply ih y rfl
      intro c d hcd
      apply hp c d
      exact adjacent_of_factor (factor_trans (factor_of_adjacent hcd)
        ⟨[a],[],by simp [List.append_assoc]⟩)

lemma legalPair_inflate (sigma : Substitution A) (hne : NonErasing sigma)
    {a b : A} (hab : LegalPair sigma a b) :
    WordPath (LegalPair sigma) (sourceFirst sigma hne a) (sigma a) (sourceFirst sigma hne b) := by
  obtain ⟨depth,root,hpair⟩ := hab
  have hf := factor_substitute sigma (factor_of_adjacent hpair)
  simp only [Foundations.WordSubstitution.substituteWord, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hf
  have hb : sigma b = sourceFirst sigma hne b :: (sigma b).tail := by
    obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil (hne.image_ne_nil b)
    simp [sourceFirst,hc]
  have hsmall : Factor (sigma a ++ [sourceFirst sigma hne b])
      (Foundations.WordSubstitution.substituteWord sigma (Foundations.WordSubstitution.substituteIterate sigma depth root)) := by
    apply factor_trans (v := sigma a ++ sigma b) ?_ hf
    refine ⟨[],(sigma b).tail,?_⟩
    simp only [List.nil_append, List.append_assoc, List.singleton_append]
    exact congrArg (fun u : List A => sigma a ++ u) hb
  apply path_of_word _ _ _ ?_ (fun c d hcd => ?_)
  · obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil (hne.image_ne_nil a)
    simp [sourceFirst,hc]
  · apply legalPair_of_factor sigma (depth := depth+1) (root := root)
    exact factor_trans (factor_of_adjacent hcd) hsmall

/-- All legal pairs occur in ONE actual iterate, uniformly for every source. -/
theorem common_iterate (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root : A) :
    ∃ depth, ∀ a b, LegalPair sigma a b ↔ Adjacent (Foundations.WordSubstitution.substituteIterate sigma depth root) a b := by
  classical
  let S := {ab : A × A // LegalPair sigma ab.1 ab.2}
  let witness (ab : S) : ℕ := ab.property.choose
  let ancestor (ab : S) : A := ab.property.choose_spec.choose
  have hw (ab : S) : Adjacent (Foundations.WordSubstitution.substituteIterate sigma (witness ab) (ancestor ab)) ab.val.1 ab.val.2 :=
    ab.property.choose_spec.choose_spec
  let bound : ℕ := ∑ ab : S, witness ab
  refine ⟨B.exponent+bound, fun a b => ⟨?_,fun h => ⟨_,root,h⟩⟩⟩
  intro hab
  let ab : S := ⟨(a,b),hab⟩
  have hd : witness ab ≤ bound := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ab)
  have hsub : ancestor ab ∈ Foundations.WordSubstitution.substituteIterate sigma (B.exponent+bound-witness ab) root :=
    occurs_later sigma hne B _ (by omega) root (ancestor ab)
  have hf := factor_substitute (Foundations.WordSubstitution.substituteIterate sigma (witness ab)) (factor_of_mem hsub)
  simp only [Foundations.WordSubstitution.substituteWord_singleton] at hf
  have hsum : B.exponent+bound-witness ab+witness ab = B.exponent+bound := by omega
  rw [← iterate_add,hsum] at hf
  exact adjacent_of_factor (factor_trans (factor_of_adjacent (hw ab)) hf)

/-- The finite language check succeeds for every source with positive-block data. -/
theorem exists_languageCheck (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root : A) : ∃ depth, languageCheck sigma hne root depth = true := by
  classical
  obtain ⟨depth,heq⟩ := common_iterate sigma hne B root
  refine ⟨depth, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true_eq.mpr
    intro a
    obtain ⟨b,hb⟩ := legalPair_right sigma hne B root a
    exact ⟨b,(heq a b).1 hb⟩
  · apply decide_eq_true_eq.mpr
    intro a b hab
    apply (pathCheck_iff _ _ _ _).2
    exact path_mono (fun c d hcd => (heq c d).1 hcd)
      (legalPair_inflate sigma hne ((heq a b).2 hab))

theorem returnLattice_eq_top (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root : A)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ := by
  obtain ⟨depth,hc⟩ := exists_languageCheck sigma hne B root
  exact returnLattice_eq_top_of_original_check sigma hne root depth hc hirr beta hb hroot

/-! ## Uniform executable return-lattice certificate -/

def positiveBlockCheck (sigma : Substitution A) (n : ℕ) : Bool :=
  decide ((∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate sigma n a) ∧
    ∀ a, 2 ≤ (Foundations.WordSubstitution.substituteIterate sigma n a).length)

def PositiveBlock.ofCheck (sigma : Substitution A) (n : ℕ)
    (h : positiveBlockCheck sigma n = true) : PositiveBlock sigma :=
  ⟨n, (of_decide_eq_true h).1, (of_decide_eq_true h).2⟩

def returnCheck (sigma : Substitution A) (root : A) (depth : ℕ) : Bool :=
  let w := Foundations.WordSubstitution.substituteIterate sigma depth root
  decide ((∀ a, ∃ b, Adjacent w a b) ∧
    ∀ a b, Relation.EqvGen (SharedLeftNeighbour w) a b)

theorem returnCheck_sound (sigma : Substitution A) (root : A) (depth : ℕ)
    (hc : returnCheck sigma root depth = true) :
    SubstitutionRecurrence.returnLattice sigma = ⊤ := by
  obtain ⟨hright,hconnected⟩ := of_decide_eq_true hc
  exact returnLattice_eq_top_of_connected sigma root depth hright hconnected

theorem prefixReturns_of_returnCheck (sigma : Substitution A) (AT : AlphabetTable A)
    (root : A) (depth : ℕ) (hc : returnCheck sigma root depth = true) :
    Foundations.Substitutions.Geometry.GammaLastChild.PrefixReturns sigma AT :=
  Foundations.Substitutions.Geometry.GammaLastChild.prefixReturns_of_top sigma AT
    (returnCheck_sound sigma root depth hc)

theorem exists_returnCheck (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root : A)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    ∃ depth, returnCheck sigma root depth = true := by
  obtain ⟨depth,hcheck⟩ := exists_languageCheck sigma hne B root
  let C := LanguageCertificate.ofCheck sigma hne root depth hcheck
  have hsep := IrreducibleReturnLattice.return_separation sigma C
    (by rwa [action_charpoly]) beta hb (by rwa [action_charpoly])
  have hconn := connected_of_return_separation _ root C.right hsep
  exact ⟨depth, decide_eq_true_eq.mpr ⟨C.right, hconn⟩⟩

def findReturnDepth (sigma : Substitution A) (root : A) : ℕ → Option ℕ
  | 0 => none
  | fuel+1 => if returnCheck sigma root fuel then some fuel else findReturnDepth sigma root fuel

theorem findReturnDepth_sound (sigma : Substitution A) (root : A) (fuel depth : ℕ)
    (h : findReturnDepth sigma root fuel = some depth) : returnCheck sigma root depth = true := by
  induction fuel with
  | zero => cases h
  | succ fuel ih =>
    simp only [findReturnDepth] at h
    split_ifs at h with hc
    · cases h; exact hc
    · exact ih h

/-- The ONE source-driven search eventually succeeds for every non-erasing,
primitive/growing source with ORIGINAL irreducible expanding characteristic polynomial. -/
theorem findReturnDepth_complete (sigma : Substitution A) (hne : NonErasing sigma)
    (B : PositiveBlock sigma) (root : A)
    (hirr : Irreducible (originalMatrix sigma).charpoly) (beta : ℝ) (hb : 1 < beta)
    (hroot : Polynomial.aeval beta (originalMatrix sigma).charpoly = 0) :
    ∃ fuel depth, findReturnDepth sigma root fuel = some depth := by
  obtain ⟨depth,hc⟩ := exists_returnCheck sigma hne B root hirr beta hb hroot
  exact ⟨depth+1,depth,by simp [findReturnDepth,hc]⟩

/-! ## Ordinary primitivity supplies the finite positive-block artifact -/

theorem exists_long_image (sigma : Substitution A) (hne : NonErasing sigma)
    (P : Foundations.Spectral.PerronData sigma) (root : A) :
    ∃ a, 2 ≤ (sigma a).length := by
  classical
  by_contra h
  push_neg at h
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset A)
    P.omega_dual ⟨root,Finset.mem_univ _⟩
  have hlen : (sigma a).length = 1 := by
    have hp := List.length_pos_of_ne_nil (hne.image_ne_nil a)
    have hn := h a
    omega
  obtain ⟨b,hb⟩ := List.length_eq_one_iff.mp hlen
  have he := Foundations.Substitutions.Geometry.ExactGamma.sigma_letters_omega_dual_sum sigma P a
  rw [hb] at he
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  have hm := hmax b (Finset.mem_univ b)
  have hp := P.omega_dual_pos a
  have hl := P.lam_gt_one
  nlinarith

/-- One construction for every ordinary primitive source; growth is derived,
not supplied as an additional source-specific assumption. -/
def PositiveBlock.ofPrimitive (sigma : Substitution A) (hne : NonErasing sigma)
    (P : Foundations.Spectral.PerronData sigma) (root : A) (k : ℕ)
    (hk : ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate sigma k a) :
    PositiveBlock sigma where
  exponent := k+1
  contains a b := by
    obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil (hne.image_ne_nil a)
    rw [Nat.add_comm k 1,iterate_add]
    simp only [Foundations.WordSubstitution.substituteIterate_succ,
      Foundations.WordSubstitution.substituteIterate_zero,
      Foundations.WordSubstitution.substituteWord_singleton,hc]
    apply List.mem_flatMap.mpr
    exact ⟨c,by simp,hk c b⟩
  length_two a := by
    obtain ⟨g,hg⟩ := exists_long_image sigma hne P root
    have hf := factor_substitute sigma (factor_of_mem (hk a g))
    simp only [Foundations.WordSubstitution.substituteWord_singleton] at hf
    obtain ⟨pre,post,hf⟩ := hf
    rw [Foundations.WordSubstitution.substituteIterate_succ,hf]
    simp only [List.length_append]
    omega

/-- Completeness for the usual primitive, non-erasing expanding class, with
irreducibility imposed on the ORIGINAL incidence characteristic polynomial. -/
theorem findReturnDepth_complete_of_primitive (sigma : Substitution A)
    (hne : NonErasing sigma) (P : Foundations.Spectral.PerronData sigma) (root : A)
    (hprimitive : ∃ k, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate sigma k a)
    (hirr : Irreducible (originalMatrix sigma).charpoly)
    (hroot : Polynomial.aeval P.lam (originalMatrix sigma).charpoly = 0) :
    ∃ fuel depth, findReturnDepth sigma root fuel = some depth := by
  obtain ⟨k,hk⟩ := hprimitive
  exact findReturnDepth_complete sigma hne (PositiveBlock.ofPrimitive sigma hne P root k hk)
    root hirr P.lam P.lam_gt_one hroot

/-- The expanding root condition follows from the supplied Perron datum;
it is not an extra premise imposed on return-data production. -/
theorem original_perron_root (sigma : Substitution A)
    (P : Foundations.Spectral.PerronData sigma) (root : A) :
    Polynomial.aeval P.lam (originalMatrix sigma).charpoly = 0 := by
  let M : Matrix A A ℝ := (originalMatrix sigma).map (algebraMap ℚ ℝ)
  have he : M.mulVec P.omega = P.lam • P.omega := by
    ext i
    simpa [M,originalMatrix,Foundations.WordSubstitution.incidenceMatrix,Matrix.mulVec,
      dotProduct,Pi.smul_apply] using P.eigen_omega i
  have hne : P.omega ≠ 0 := by
    intro h
    have hp := P.omega_pos root
    rw [h] at hp
    simp at hp
  have hd : (Matrix.scalar A P.lam - M).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨P.omega,hne,?_⟩
    rw [Matrix.sub_mulVec,he]
    ext i
    simp [Matrix.scalar_apply,Matrix.mulVec_diagonal,Pi.smul_apply]
  rw [Polynomial.aeval_def,← Polynomial.eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
  exact hd

theorem uniform_return_data_complete (sigma : Substitution A) (hne : NonErasing sigma)
    (P : Foundations.Spectral.PerronData sigma) (root : A)
    (hprimitive : ∃ k, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate sigma k a)
    (hirr : Irreducible (originalMatrix sigma).charpoly) :
    ∃ fuel depth, findReturnDepth sigma root fuel = some depth :=
  findReturnDepth_complete_of_primitive sigma hne P root hprimitive hirr
    (original_perron_root sigma P root)

#print axioms uniform_return_data_complete

#print axioms findReturnDepth_complete_of_primitive

#print axioms findReturnDepth_complete
#print axioms prefixReturns_of_returnCheck

#print axioms exists_languageCheck
#print axioms returnLattice_eq_top
end Foundations.Substitutions.UniformSourceLanguage
