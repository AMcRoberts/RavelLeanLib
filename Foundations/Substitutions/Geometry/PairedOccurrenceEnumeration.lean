import Mathlib

/-! Complete paired occurrences over an ordered field. This is local
substitution geometry, not a source-language or same-MEF realisation theorem.
No classical section, choice witnesses, degree restriction or word cap. -/
namespace PairedOccurrenceEnumeration

variable {Label K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def prefixOffset (ell : Label → K) : List Label → ℕ → K
  | _, 0 => 0
  | [], _+1 => 0
  | a::w, j+1 => ell a + prefixOffset ell w j

structure SubstitutionData (Label K : Type*) where
  beta : K
  word : Label → List Label
  length : Label → K

structure PairState (Label K : Type*) where
  plusLabel : Label
  minusLabel : Label
  plusLeft : K
  minusLeft : K

def separation (s : PairState Label K) : K := s.minusLeft-s.plusLeft

def InteriorOverlap (sys : SubstitutionData Label K) (s : PairState Label K) : Prop :=
  s.plusLeft < s.minusLeft+sys.length s.minusLabel ∧
    s.minusLeft < s.plusLeft+sys.length s.plusLabel

def allIndexPairs (sys : SubstitutionData Label K) (s : PairState Label K) : List (ℕ×ℕ) :=
  (List.range (sys.word s.plusLabel).length).flatMap fun j =>
    (List.range (sys.word s.minusLabel).length).map fun k => (j,k)

def childAt (sys : SubstitutionData Label K) (s : PairState Label K) (j k : ℕ) :
    Option (PairState Label K) :=
  match (sys.word s.plusLabel)[j]?, (sys.word s.minusLabel)[k]? with
  | some a, some b => some ⟨a,b,
      sys.beta*s.plusLeft+prefixOffset sys.length (sys.word s.plusLabel) j,
      sys.beta*s.minusLeft+prefixOffset sys.length (sys.word s.minusLabel) k⟩
  | _, _ => none

def LegalPairStep (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) : Prop :=
  (sys.word s.plusLabel)[j]?=some t.plusLabel ∧
  (sys.word s.minusLabel)[k]?=some t.minusLabel ∧
  t.plusLeft=sys.beta*s.plusLeft+prefixOffset sys.length (sys.word s.plusLabel) j ∧
  t.minusLeft=sys.beta*s.minusLeft+prefixOffset sys.length (sys.word s.minusLabel) k

theorem childAt_of_legal (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) (h : LegalPairStep sys s t j k) : childAt sys s j k=some t := by
  rcases h with ⟨ha,hb,hx,hy⟩
  cases t with
  | mk a b x y =>
    simp only at ha hb hx hy
    simp [childAt,ha,hb]
    exact ⟨hx.symm,hy.symm⟩

theorem legal_of_childAt (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) (h : childAt sys s j k=some t) : LegalPairStep sys s t j k := by
  unfold childAt at h
  cases ha : (sys.word s.plusLabel)[j]? with
  | none => simp [ha] at h
  | some a =>
    cases hb : (sys.word s.minusLabel)[k]? with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      cases h
      exact ⟨ha,hb,rfl,rfl⟩

/-- The successful occurrences already supply both index bounds. -/
theorem legal_indices (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) (h : LegalPairStep sys s t j k) : (j,k) ∈ allIndexPairs sys s := by
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp h.1
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp h.2.1
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_range.mpr hj,?_⟩
  exact List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩

def overlaps (sys : SubstitutionData Label K) (s : PairState Label K) : Bool :=
  decide (s.plusLeft < s.minusLeft+sys.length s.minusLabel) &&
    decide (s.minusLeft < s.plusLeft+sys.length s.plusLabel)

theorem overlaps_iff (sys : SubstitutionData Label K) (s : PairState Label K) :
    overlaps sys s=true ↔ InteriorOverlap sys s := by
  simp [overlaps,InteriorOverlap]

def overlappingChildren (sys : SubstitutionData Label K) (s : PairState Label K) :
    List ((ℕ×ℕ) × PairState Label K) :=
  (allIndexPairs sys s).filterMap fun jk =>
    match childAt sys s jk.1 jk.2 with
    | none => none
    | some t => if overlaps sys t then some (jk,t) else none

/-- Complete without an external index-bound hypothesis. -/
theorem every_legal_child_is_enumerated (sys : SubstitutionData Label K)
    (s t : PairState Label K) (j k : ℕ)
    (h : LegalPairStep sys s t j k) (ho : InteriorOverlap sys t) :
    ((j,k),t) ∈ overlappingChildren sys s := by
  apply List.mem_filterMap.mpr
  refine ⟨(j,k),legal_indices sys s t j k h,?_⟩
  simp [childAt_of_legal sys s t j k h,(overlaps_iff sys t).mpr ho]

theorem every_enumerated_child_is_legal (sys : SubstitutionData Label K)
    (s t : PairState Label K) (j k : ℕ)
    (h : ((j,k),t) ∈ overlappingChildren sys s) :
    LegalPairStep sys s t j k ∧ InteriorOverlap sys t := by
  obtain ⟨⟨j',k'⟩,_,hout⟩ := List.mem_filterMap.mp h
  cases hc : childAt sys s j' k' with
  | none => simp [hc] at hout
  | some u =>
    by_cases hu : overlaps sys u=true
    · simp [hc,hu] at hout
      rcases hout with ⟨⟨hj,hk⟩,ht⟩
      subst j'
      subst k'
      subst u
      exact ⟨legal_of_childAt sys s t j k hc,(overlaps_iff sys t).mp hu⟩
    · have hf : overlaps sys u=false := by
        cases hv : overlaps sys u with
        | false => rfl
        | true => exact False.elim (hu hv)
      simp [hc,hf] at hout

theorem mem_children_iff (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) : ((j,k),t) ∈ overlappingChildren sys s ↔
      LegalPairStep sys s t j k ∧ InteriorOverlap sys t :=
  ⟨every_enumerated_child_is_legal sys s t j k,
    fun h => every_legal_child_is_enumerated sys s t j k h.1 h.2⟩

def translate (c : K) (s : PairState Label K) : PairState Label K :=
  ⟨s.plusLabel,s.minusLabel,s.plusLeft+c,s.minusLeft+c⟩

def normalise (s : PairState Label K) : PairState Label K :=
  ⟨s.plusLabel,s.minusLabel,0,separation s⟩

theorem normalise_eq_translate (s : PairState Label K) :
    normalise s=translate (-s.plusLeft) s := by
  cases s
  simp [normalise,translate,separation,sub_eq_add_neg]

theorem translate_overlap_iff (sys : SubstitutionData Label K)
    (s : PairState Label K) (c : K) :
    InteriorOverlap sys (translate c s) ↔ InteriorOverlap sys s := by
  change (s.plusLeft+c < s.minusLeft+c+sys.length s.minusLabel ∧
    s.minusLeft+c < s.plusLeft+c+sys.length s.plusLabel) ↔ _
  rw [add_right_comm s.minusLeft c (sys.length s.minusLabel),
    add_right_comm s.plusLeft c (sys.length s.plusLabel)]
  simp only [add_lt_add_iff_right,InteriorOverlap]

theorem normalise_overlap_iff (sys : SubstitutionData Label K)
    (s : PairState Label K) : InteriorOverlap sys (normalise s) ↔ InteriorOverlap sys s := by
  rw [normalise_eq_translate,translate_overlap_iff]

theorem translate_legal_iff (sys : SubstitutionData Label K)
    (s t : PairState Label K) (j k : ℕ) (c : K) :
    LegalPairStep sys (translate c s) (translate (sys.beta*c) t) j k ↔
      LegalPairStep sys s t j k := by
  simp only [LegalPairStep,translate,mul_add]
  rw [add_right_comm (sys.beta*s.plusLeft) (sys.beta*c)
      (prefixOffset sys.length (sys.word s.plusLabel) j),
    add_right_comm (sys.beta*s.minusLeft) (sys.beta*c)
      (prefixOffset sys.length (sys.word s.minusLabel) k)]
  simp only [add_left_inj,add_right_inj]

theorem legal_child_separation (sys : SubstitutionData Label K)
    (s t : PairState Label K) (j k : ℕ) (h : LegalPairStep sys s t j k) :
    separation t=sys.beta*separation s+
      (prefixOffset sys.length (sys.word s.minusLabel) k-
        prefixOffset sys.length (sys.word s.plusLabel) j) := by
  rcases h with ⟨_,_,hp,hm⟩
  unfold separation
  rw [hp,hm]
  ring

/-! An actual return-translation carrier, kept separately from the local
offset. Lambda and Lambda' must be the actual source boundary families;
membership in their arithmetic span is NOT used as realisation. -/
structure Occurrence (sys : SubstitutionData Label K) (a : Label) where
  index : ℕ
  label : Label
  atIndex : (sys.word a)[index]?=some label

def firstOccurrence (sys : SubstitutionData Label K) (a : Label)
    (hne : sys.word a ≠ []) : Occurrence sys a :=
  match hw : sys.word a with
  | [] => False.elim (hne hw)
  | b::_ => ⟨0,b,by simp [hw]⟩

structure ReturnWitness (Lambda : Label → K → Prop) (y : K) where
  label : Label
  left : K
  atLeft : Lambda label left
  atRight : Lambda label (left+y)

structure ReturnLicensed (Lambda : Label → K → Prop) (s : PairState Label K) where
  shift : K
  plusMember : Lambda s.plusLabel s.plusLeft
  minusMember : Lambda s.minusLabel (s.minusLeft+shift)
  returning : ReturnWitness Lambda shift

def SourceImages (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) : Prop :=
  ∀ a x, Lambda a x → ∀ j b, (sys.word a)[j]?=some b →
    Lambda' b (sys.beta*x+prefixOffset sys.length (sys.word a) j)

def inflateReturn (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) (himages : SourceImages sys Lambda Lambda')
    (hne : ∀ a, sys.word a ≠ []) (y : K) (r : ReturnWitness Lambda y) :
    ReturnWitness Lambda' (sys.beta*y) := by
  let o := firstOccurrence sys r.label (hne r.label)
  refine ⟨o.label,sys.beta*r.left+prefixOffset sys.length (sys.word r.label) o.index,
    himages r.label r.left r.atLeft o.index o.label o.atIndex,?_⟩
  have h := himages r.label (r.left+y) r.atRight o.index o.label o.atIndex
  convert h using 1 <;> ring

/-- Every local child inherits its parent's SAME global return witness,
inflated by beta. There is no post hoc pruning of the child list. -/
def inflateLicensed (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) (himages : SourceImages sys Lambda Lambda')
    (hne : ∀ a, sys.word a ≠ []) (s t : PairState Label K) (j k : ℕ)
    (r : ReturnLicensed Lambda s) (h : LegalPairStep sys s t j k) :
    ReturnLicensed Lambda' t := by
  refine ⟨sys.beta*r.shift,?_,?_,inflateReturn sys Lambda Lambda' himages hne r.shift r.returning⟩
  · rw [h.2.2.1]
    exact himages s.plusLabel s.plusLeft r.plusMember j t.plusLabel h.1
  · rw [h.2.2.2]
    have ht := himages s.minusLabel (s.minusLeft+r.shift) r.minusMember k t.minusLabel h.2.1
    convert ht using 1 <;> ring

def enumeratedLicensed (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) (himages : SourceImages sys Lambda Lambda')
    (hne : ∀ a, sys.word a ≠ []) (s t : PairState Label K) (j k : ℕ)
    (r : ReturnLicensed Lambda s) (h : ((j,k),t) ∈ overlappingChildren sys s) :
    ReturnLicensed Lambda' t :=
  inflateLicensed sys Lambda Lambda' himages hne s t j k r
    ((every_enumerated_child_is_legal sys s t j k h).1)

def translatedFamily (Lambda : Label → K → Prop) (c : K) : Label → K → Prop :=
  fun a x => Lambda a (x-c)

def translateLicensed (Lambda : Label → K → Prop) (s : PairState Label K)
    (c : K) (r : ReturnLicensed Lambda s) :
    ReturnLicensed (translatedFamily Lambda c) (translate c s) := by
  refine ⟨r.shift,?_,?_,r.returning.label,r.returning.left+c,?_,?_⟩
  · simpa [translatedFamily,translate] using r.plusMember
  · change Lambda s.minusLabel (s.minusLeft+c+r.shift-c)
    rw [show s.minusLeft+c+r.shift-c=s.minusLeft+r.shift by ring]
    exact r.minusMember
  · simpa [translatedFamily] using r.returning.atLeft
  · change Lambda r.returning.label (r.returning.left+c+r.shift-c)
    rw [show r.returning.left+c+r.shift-c=r.returning.left+r.shift by ring]
    exact r.returning.atRight

def normaliseLicensed (Lambda : Label → K → Prop) (s : PairState Label K)
    (r : ReturnLicensed Lambda s) :
    ReturnLicensed (translatedFamily Lambda (-s.plusLeft)) (normalise s) := by
  rw [normalise_eq_translate]
  exact translateLicensed Lambda s (-s.plusLeft) r

theorem translated_source_images (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) (himages : SourceImages sys Lambda Lambda')
    (c : K) : SourceImages sys (translatedFamily Lambda c)
      (translatedFamily Lambda' (sys.beta*c)) := by
  intro a x hx j b ho
  change Lambda' b (sys.beta*x+prefixOffset sys.length (sys.word a) j-sys.beta*c)
  have h := himages a (x-c) hx j b ho
  rw [show sys.beta*x+prefixOffset sys.length (sys.word a) j-sys.beta*c =
      sys.beta*(x-c)+prefixOffset sys.length (sys.word a) j by ring]
  exact h

/-- Necessary arithmetic test extracted from the REAL witnesses. The
converse is deliberately not claimed. The shift and local offset differ. -/
theorem licensed_separation_mem (Lambda : Label → K → Prop)
    (Gamma : AddSubgroup K) (origin : K)
    (hcoset : ∀ a x, Lambda a x → x-origin ∈ Gamma)
    (s : PairState Label K) (r : ReturnLicensed Lambda s) : separation s ∈ Gamma := by
  have hy : r.shift ∈ Gamma := by
    have h := Gamma.sub_mem
      (hcoset r.returning.label (r.returning.left+r.shift) r.returning.atRight)
      (hcoset r.returning.label r.returning.left r.returning.atLeft)
    convert h using 1 <;> ring
  have h := Gamma.sub_mem (Gamma.sub_mem
    (hcoset s.minusLabel (s.minusLeft+r.shift) r.minusMember)
    (hcoset s.plusLabel s.plusLeft r.plusMember)) hy
  convert h using 1 <;> unfold separation; ring

/-- The fractional-residue obstruction is incompatible with the return
carrier in EVERY dimension, provided the original length map is injective.
This is a necessary arithmetic exclusion, not sufficiency of lattice
membership for source realisation. -/
theorem fractional_offset_excludes_return_carrier {I : Type*}
    (L : (I → ℤ) →+ K) (hinj : Function.Injective L)
    (q : ℕ) (z : I → ℤ) (hdiv : ∃ i, ¬ (q:ℤ) ∣ z i)
    (Lambda : Label → K → Prop) (origin : K)
    (hcoset : ∀ a x, Lambda a x → x-origin ∈ L.range)
    (s : PairState Label K) (hscaled : (q:K)*separation s=L z)
    (r : ReturnLicensed Lambda s) : False := by
  obtain ⟨w,hw⟩ := licensed_separation_mem Lambda L.range origin hcoset s r
  have he : L z=L (q • w) := by
    rw [map_nsmul,hw]
    simpa only [nsmul_eq_mul] using hscaled.symm
  have hz := hinj he
  obtain ⟨i,hi⟩ := hdiv
  apply hi
  refine ⟨w i,?_⟩
  have hc := congrFun hz i
  simpa only [Pi.smul_apply,nsmul_eq_mul] using hc

/-! Exact mass of a complete interval partition. The next identities
use every occurrence before applying the positive-overlap filter. -/
def intervalOverlap (a b c d : K) : K := max 0 (min b d-max a c)

def stateMass (sys : SubstitutionData Label K) (s : PairState Label K) : K :=
  intervalOverlap s.plusLeft (s.plusLeft+sys.length s.plusLabel)
    s.minusLeft (s.minusLeft+sys.length s.minusLabel)

def rawChildMass (sys : SubstitutionData Label K) (s : PairState Label K) (jk : ℕ×ℕ) : K :=
  match childAt sys s jk.1 jk.2 with
  | none => 0
  | some t => stateMass sys t

theorem nonoverlap_mass_zero (sys : SubstitutionData Label K) (s : PairState Label K)
    (h : ¬ InteriorOverlap sys s) : stateMass sys s=0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  by_cases hp : s.plusLeft < s.minusLeft+sys.length s.minusLabel
  · have hm : s.plusLeft+sys.length s.plusLabel ≤ s.minusLeft :=
      le_of_not_gt (fun hm => h ⟨hp,hm⟩)
    exact (min_le_left _ _).trans (hm.trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((le_of_not_gt hp).trans (le_max_left _ _))

theorem overlap_comm (a b c d : K) : intervalOverlap a b c d=intervalOverlap c d a b := by
  simp only [intervalOverlap,min_comm,max_comm]

theorem overlap_min_formula (a b L R : K) (hab : a ≤ b) (hLR : L ≤ R) :
    intervalOverlap a b L R=(min b R-min a R)-(min b L-min a L) := by
  simp only [intervalOverlap,min_def,max_def]
  split_ifs <;> linarith

theorem overlap_split (a b c L R : K) (hab : a ≤ b) (hbc : b ≤ c) (hLR : L ≤ R) :
    intervalOverlap a b L R+intervalOverlap b c L R=intervalOverlap a c L R := by
  rw [overlap_min_formula a b L R hab hLR,overlap_min_formula b c L R hbc hLR,
    overlap_min_formula a c L R (hab.trans hbc) hLR]
  ring

def wordLength (ell : Label → K) : List Label → K
  | [] => 0
  | a::w => ell a+wordLength ell w

theorem geometric_words_nonempty (sys : SubstitutionData Label K)
    (hb : 0 < sys.beta) (hell : ∀ a, 0 < sys.length a)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a) :
    ∀ a, sys.word a ≠ [] := by
  intro a hw
  have h := hlen a
  rw [hw,wordLength] at h
  exact (ne_of_gt (mul_pos hb (hell a))) h.symm

def enumeratedLicensedOfGeometry (sys : SubstitutionData Label K)
    (Lambda Lambda' : Label → K → Prop) (himages : SourceImages sys Lambda Lambda')
    (hb : 0 < sys.beta) (hell : ∀ a, 0 < sys.length a)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s t : PairState Label K) (j k : ℕ) (r : ReturnLicensed Lambda s)
    (h : ((j,k),t) ∈ overlappingChildren sys s) : ReturnLicensed Lambda' t :=
  enumeratedLicensed sys Lambda Lambda' himages
    (geometric_words_nonempty sys hb hell hlen) s t j k r h

def wordSum (ell : Label → K) (f : Label → K → K) : List Label → K → K
  | [], _ => 0
  | a::w, x => f a x+wordSum ell f w (x+ell a)

def occurrenceTerm (ell : Label → K) (f : Label → K → K)
    (w : List Label) (x : K) (j : ℕ) : K :=
  match w[j]? with
  | none => 0
  | some a => f a (x+prefixOffset ell w j)

theorem wordSum_range (ell : Label → K) (f : Label → K → K)
    (w : List Label) (x : K) :
    wordSum ell f w x=((List.range w.length).map (occurrenceTerm ell f w x)).sum := by
  induction w generalizing x with
  | nil => simp [wordSum]
  | cons a w ih =>
    simp only [wordSum,List.length_cons,List.range_succ_eq_map,
      List.map_cons,List.map_map,List.sum_cons]
    have hz : occurrenceTerm ell f (a::w) x 0=f a x := by
      simp [occurrenceTerm,prefixOffset]
    rw [hz,ih]
    congr 1
    apply congrArg List.sum
    apply congrArg (fun g : ℕ → K => (List.range w.length).map g)
    funext j
    cases hj : w[j]? <;>
      simp [occurrenceTerm,List.getElem?_cons_succ,prefixOffset,hj,Function.comp_def,add_assoc]

theorem wordLength_nonnegative (ell : Label → K) (hell : ∀ a, 0 ≤ ell a) (w : List Label) :
    0 ≤ wordLength ell w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact add_nonneg (hell a) ih

theorem wordSum_congr (ell : Label → K) (f g : Label → K → K)
    (h : ∀ a x, f a x=g a x) (w : List Label) (x : K) :
    wordSum ell f w x=wordSum ell g w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [wordSum,h,ih]

theorem word_overlap_partition (ell : Label → K) (hell : ∀ a, 0 ≤ ell a)
    (w : List Label) (x L R : K) (hLR : L ≤ R) :
    wordSum ell (fun a p => intervalOverlap p (p+ell a) L R) w x =
      intervalOverlap x (x+wordLength ell w) L R := by
  induction w generalizing x with
  | nil =>
    simp only [wordSum,wordLength,add_zero]
    rw [overlap_min_formula x x L R le_rfl hLR]
    ring
  | cons a w ih =>
    simp only [wordSum,wordLength]
    rw [ih]
    have he : (x+ell a)+wordLength ell w=x+(ell a+wordLength ell w) := by ring
    rw [he]
    apply overlap_split
    · linarith [hell a]
    · linarith [wordLength_nonnegative ell hell w]
    · exact hLR

theorem paired_words_partition (ell : Label → K) (hell : ∀ a, 0 ≤ ell a)
    (u v : List Label) (x y : K) :
    wordSum ell (fun a p => wordSum ell
      (fun b q => intervalOverlap p (p+ell a) q (q+ell b)) v y) u x =
      intervalOverlap x (x+wordLength ell u) y (y+wordLength ell v) := by
  calc
    _ = wordSum ell (fun a p => intervalOverlap p (p+ell a) y
          (y+wordLength ell v)) u x := by
      apply wordSum_congr
      intro a p
      simp_rw [overlap_comm p (p+ell a)]
      rw [word_overlap_partition ell hell v y p (p+ell a) (by linarith [hell a])]
    _ = _ := word_overlap_partition ell hell u x y (y+wordLength ell v)
      (by linarith [wordLength_nonnegative ell hell v])

theorem overlap_scale (beta : K) (hb : 0 ≤ beta) (a b c d : K) :
    intervalOverlap (beta*a) (beta*b) (beta*c) (beta*d)=beta*intervalOverlap a b c d := by
  unfold intervalOverlap
  rw [← mul_min_of_nonneg _ _ hb,← mul_max_of_nonneg _ _ hb,← mul_sub]
  simpa using (mul_max_of_nonneg 0 (min b d-max a c) hb).symm

/-- Full paired occurrence mass, before the harmless zero-overlap
filter. This is a geometric conservation law, not a recurrence assumption. -/
theorem full_child_mass (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) :
    wordSum sys.length (fun a p => wordSum sys.length
      (fun b q => intervalOverlap p (p+sys.length a) q (q+sys.length b))
      (sys.word s.minusLabel) (sys.beta*s.minusLeft))
      (sys.word s.plusLabel) (sys.beta*s.plusLeft) =
    sys.beta*intervalOverlap s.plusLeft (s.plusLeft+sys.length s.plusLabel)
      s.minusLeft (s.minusLeft+sys.length s.minusLabel) := by
  rw [paired_words_partition sys.length hell,hlen,hlen]
  rw [← mul_add,← mul_add]
  exact overlap_scale _ hb _ _ _ _

theorem list_sum_flatMap {X Y : Type*} (xs : List X) (f : X → List Y) (g : Y → K) :
    ((xs.flatMap f).map g).sum=(xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

theorem raw_sum_eq_word_sum (sys : SubstitutionData Label K) (s : PairState Label K) :
    ((allIndexPairs sys s).map (rawChildMass sys s)).sum =
    wordSum sys.length (fun a p => wordSum sys.length
      (fun b q => intervalOverlap p (p+sys.length a) q (q+sys.length b))
      (sys.word s.minusLabel) (sys.beta*s.minusLeft))
      (sys.word s.plusLabel) (sys.beta*s.plusLeft) := by
  rw [allIndexPairs,list_sum_flatMap,wordSum_range]
  apply congrArg List.sum
  apply congrArg (fun g : ℕ → K => (List.range (sys.word s.plusLabel).length).map g)
  funext j
  simp only [List.map_map]
  cases ha : (sys.word s.plusLabel)[j]? with
  | none => simp [occurrenceTerm,rawChildMass,childAt,ha,Function.comp_def]
  | some a =>
    simp only [occurrenceTerm,ha]
    rw [wordSum_range]
    apply congrArg List.sum
    apply congrArg (fun g : ℕ → K => (List.range (sys.word s.minusLabel).length).map g)
    funext k
    cases hb : (sys.word s.minusLabel)[k]? <;>
      simp [occurrenceTerm,rawChildMass,childAt,stateMass,ha,hb,Function.comp_def]

theorem filtered_mass_eq_raw (sys : SubstitutionData Label K) (s : PairState Label K)
    (xs : List (ℕ×ℕ)) :
    ((xs.filterMap fun jk => match childAt sys s jk.1 jk.2 with
      | none => none
      | some t => if overlaps sys t then some (jk,t) else none).map
        (fun e => stateMass sys e.2)).sum = (xs.map (rawChildMass sys s)).sum := by
  induction xs with
  | nil => simp
  | cons jk xs ih =>
    cases hc : childAt sys s jk.1 jk.2 with
    | none => simp [hc,rawChildMass,ih]
    | some t =>
      by_cases ho : overlaps sys t=true
      · simp [hc,ho,rawChildMass,ih]
      · have hf : overlaps sys t=false := Bool.eq_false_iff.mpr ho
        have hz : stateMass sys t=0 := nonoverlap_mass_zero sys t
          (fun h => ho ((overlaps_iff sys t).mpr h))
        simp [hc,hf,rawChildMass,hz,ih]

/-- The actual indexed FILTERED list has exactly the inflated parent
mass. In particular this does not infer conservation from graph closure. -/
theorem enumerated_child_mass (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) :
    ((overlappingChildren sys s).map (fun e => stateMass sys e.2)).sum =
      sys.beta*stateMass sys s := by
  rw [overlappingChildren,filtered_mass_eq_raw,raw_sum_eq_word_sum]
  exact full_child_mass sys hell hb hlen s

theorem overlap_mass_positive (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (s : PairState Label K)
    (h : InteriorOverlap sys s) : 0 < stateMass sys s := by
  have hminmax : max s.plusLeft s.minusLeft <
      min (s.plusLeft+sys.length s.plusLabel) (s.minusLeft+sys.length s.minusLabel) :=
    max_lt (lt_min (lt_add_of_pos_right _ (hell s.plusLabel)) h.1)
      (lt_min h.2 (lt_add_of_pos_right _ (hell s.minusLabel)))
  exact (sub_pos.mpr hminmax).trans_le (le_max_right _ _)

theorem enumerated_children_nonempty (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (hb : 0 < sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) (hs : InteriorOverlap sys s) :
    overlappingChildren sys s ≠ [] := by
  intro he
  have hm := enumerated_child_mass sys (fun a => (hell a).le) hb.le hlen s
  rw [he,List.map_nil,List.sum_nil] at hm
  exact (ne_of_gt (mul_pos hb (overlap_mass_positive sys hell s hs))) hm.symm

/-! Candidate filtering records a loss term. A cycle in the candidate
list must not be called a full closed trap after deleting its exits. -/
def SameFootprint (sys : SubstitutionData Label K) (s : PairState Label K) : Prop :=
  s.plusLeft=s.minusLeft ∧ sys.length s.plusLabel=sys.length s.minusLabel

def sameFootprint (sys : SubstitutionData Label K) (s : PairState Label K) : Bool :=
  decide (s.plusLeft=s.minusLeft) && decide (sys.length s.plusLabel=sys.length s.minusLabel)

theorem sameFootprint_iff (sys : SubstitutionData Label K) (s : PairState Label K) :
    sameFootprint sys s=true ↔ SameFootprint sys s := by
  simp [sameFootprint,SameFootprint]

def Coincident (s : PairState Label K) : Prop :=
  s.plusLabel=s.minusLabel ∧ s.plusLeft=s.minusLeft

theorem footprint_iff_coincident (sys : SubstitutionData Label K)
    (hinj : Function.Injective sys.length) (s : PairState Label K) :
    SameFootprint sys s ↔ Coincident s := by
  constructor
  · rintro ⟨hx,hl⟩
    exact ⟨hinj hl,hx⟩
  · rintro ⟨hl,hx⟩
    exact ⟨hx,congrArg sys.length hl⟩

def candidateMass (sys : SubstitutionData Label K) (s : PairState Label K) : K :=
  (((overlappingChildren sys s).filter (fun e => !(sameFootprint sys e.2))).map
    (fun e => stateMass sys e.2)).sum

def footprintMass (sys : SubstitutionData Label K) (s : PairState Label K) : K :=
  (((overlappingChildren sys s).filter (fun e => sameFootprint sys e.2)).map
    (fun e => stateMass sys e.2)).sum

def retainedMass (sys : SubstitutionData Label K) (s : PairState Label K)
    (keep : PairState Label K → Bool) : K :=
  (((overlappingChildren sys s).filter (fun e => keep e.2)).map
    (fun e => stateMass sys e.2)).sum

def rejectedMass (sys : SubstitutionData Label K) (s : PairState Label K)
    (keep : PairState Label K → Bool) : K := retainedMass sys s (fun t => !(keep t))

theorem list_filter_mass_partition {X : Type*} (xs : List X) (p : X → Bool) (w : X → K) :
    ((xs.filter p).map w).sum+((xs.filter fun x => !(p x)).map w).sum=(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> simp [hp,ih,add_assoc,add_left_comm,add_comm]

theorem candidate_mass_plus_footprint_mass (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) : candidateMass sys s+footprintMass sys s =
      sys.beta*stateMass sys s := by
  rw [← enumerated_child_mass sys hell hb hlen s]
  exact (add_comm _ _).trans (list_filter_mass_partition (overlappingChildren sys s)
    (fun e => sameFootprint sys e.2) (fun e => stateMass sys e.2))

theorem retained_mass_plus_rejected_mass (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 ≤ sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) (keep : PairState Label K → Bool) :
    retainedMass sys s keep+rejectedMass sys s keep=sys.beta*stateMass sys s := by
  rw [← enumerated_child_mass sys hell hb hlen s]
  exact list_filter_mass_partition (overlappingChildren sys s)
    (fun e => keep e.2) (fun e => stateMass sys e.2)

theorem retained_mass_positive_of_child (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (s t : PairState Label K) (j k : ℕ)
    (keep : PairState Label K → Bool)
    (hmem : ((j,k),t) ∈ overlappingChildren sys s) (hkeep : keep t=true) :
    0 < retainedMass sys s keep := by
  have hpos := overlap_mass_positive sys hell t
    (every_enumerated_child_is_legal sys s t j k hmem).2
  have hmember : stateMass sys t ∈
      (((overlappingChildren sys s).filter (fun e => keep e.2)).map
        (fun e => stateMass sys e.2)) := by
    apply List.mem_map.mpr
    exact ⟨((j,k),t),List.mem_filter.mpr ⟨hmem,hkeep⟩,rfl⟩
  apply hpos.trans_le
  apply List.single_le_sum _ _ hmember
  intro z hz
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
  exact le_max_left _ _

/-- Applies to membership in ANY proposed class, not only to immediate
coincidence removal. One rejected positive-overlap child gives strict loss. -/
theorem retained_mass_strict_of_rejected_child (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s t : PairState Label K) (j k : ℕ) (keep : PairState Label K → Bool)
    (hmem : ((j,k),t) ∈ overlappingChildren sys s) (hkeep : keep t=false) :
    retainedMass sys s keep < sys.beta*stateMass sys s := by
  have hpos := retained_mass_positive_of_child sys hell s t j k
    (fun t => !(keep t)) hmem (by simp [hkeep])
  exact (lt_add_of_pos_right (retainedMass sys s keep) hpos).trans_eq
    (retained_mass_plus_rejected_mass sys (fun a => (hell a).le) hb hlen s keep)

theorem retained_mass_full_iff_all_children (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s : PairState Label K) (keep : PairState Label K → Bool) :
    retainedMass sys s keep=sys.beta*stateMass sys s ↔
      ∀ j k t, ((j,k),t) ∈ overlappingChildren sys s → keep t=true := by
  constructor
  · intro he j k t hm
    cases hk : keep t with
    | true => rfl
    | false =>
      have hs := retained_mass_strict_of_rejected_child sys hell hb hlen s t j k keep hm hk
      rw [he] at hs
      exact False.elim ((lt_irrefl _) hs)
  · intro h
    have hf : (overlappingChildren sys s).filter (fun e => keep e.2)=
        overlappingChildren sys s := by
      apply List.filter_eq_self.mpr
      rintro ⟨⟨j,k⟩,t⟩ hm
      exact h j k t hm
    unfold retainedMass
    rw [hf]
    exact enumerated_child_mass sys (fun a => (hell a).le) hb hlen s

theorem footprint_mass_positive_of_child (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (s t : PairState Label K) (j k : ℕ)
    (hmem : ((j,k),t) ∈ overlappingChildren sys s) (hfoot : SameFootprint sys t) :
    0 < footprintMass sys s := by
  exact retained_mass_positive_of_child sys hell s t j k
    (fun t => sameFootprint sys t) hmem ((sameFootprint_iff sys t).mpr hfoot)

theorem candidate_mass_strict_of_dropped_child (sys : SubstitutionData Label K)
    (hell : ∀ a, 0 < sys.length a) (hb : 0 ≤ sys.beta)
    (hlen : ∀ a, wordLength sys.length (sys.word a)=sys.beta*sys.length a)
    (s t : PairState Label K) (j k : ℕ)
    (hmem : ((j,k),t) ∈ overlappingChildren sys s) (hfoot : SameFootprint sys t) :
    candidateMass sys s < sys.beta*stateMass sys s := by
  have hpos := footprint_mass_positive_of_child sys hell s t j k hmem hfoot
  exact (lt_add_of_pos_right (candidateMass sys s) hpos).trans_eq
    (candidate_mass_plus_footprint_mass sys (fun a => (hell a).le) hb hlen s)

#print axioms candidate_mass_plus_footprint_mass
#print axioms candidate_mass_strict_of_dropped_child
#print axioms retained_mass_plus_rejected_mass
#print axioms retained_mass_strict_of_rejected_child
/-! Sheet exchange is legal and carries an ACTUAL negative return witness.
Restoring the displayed coordinates requires the original GLOBAL shift;
we do not simply negate a local separation and declare it realised. -/
def exchangeSheets (s : PairState Label K) : PairState Label K :=
  ⟨s.minusLabel,s.plusLabel,s.minusLeft,s.plusLeft⟩

theorem exchange_separation (s : PairState Label K) :
    separation (exchangeSheets s) = - separation s := by
  simp only [separation,exchangeSheets]
  ring

theorem exchange_overlap_iff (sys : SubstitutionData Label K) (s : PairState Label K) :
    InteriorOverlap sys (exchangeSheets s) ↔ InteriorOverlap sys s := by
  exact and_comm

theorem exchange_legal_iff (sys : SubstitutionData Label K) (s t : PairState Label K)
    (j k : ℕ) : LegalPairStep sys (exchangeSheets s) (exchangeSheets t) k j ↔
      LegalPairStep sys s t j k := by
  constructor
  · rintro ⟨hb,ha,hy,hx⟩
    exact ⟨ha,hb,hx,hy⟩
  · rintro ⟨ha,hb,hx,hy⟩
    exact ⟨hb,ha,hy,hx⟩

theorem exchange_enumerated_iff (sys : SubstitutionData Label K)
    (s t : PairState Label K) (j k : ℕ) :
    ((k,j),exchangeSheets t) ∈ overlappingChildren sys (exchangeSheets s) ↔
      ((j,k),t) ∈ overlappingChildren sys s := by
  rw [mem_children_iff,mem_children_iff,exchange_legal_iff,exchange_overlap_iff]

def negativeReturn (Lambda : Label → K → Prop) (y : K) (r : ReturnWitness Lambda y) :
    ReturnWitness Lambda (-y) := by
  refine ⟨r.label,r.left+y,r.atRight,?_⟩
  simpa using r.atLeft

def exchangeLicensed (Lambda : Label → K → Prop) (s : PairState Label K)
    (r : ReturnLicensed Lambda s) :
    ReturnLicensed Lambda (translate r.shift (exchangeSheets s)) := by
  refine ⟨-r.shift,?_,?_,negativeReturn Lambda r.shift r.returning⟩
  · exact r.minusMember
  · change Lambda s.plusLabel (s.plusLeft+r.shift+-r.shift)
    simpa using r.plusMember

/-- Prefix of a child overlap CELL inside its inflated parent overlap cell.
Both sheets are used, rather than either original tile prefix alone. -/
def cellOffset (sys : SubstitutionData Label K) (s t : PairState Label K) : K :=
  max t.plusLeft t.minusLeft - sys.beta * max s.plusLeft s.minusLeft

theorem exchange_cellOffset (sys : SubstitutionData Label K) (s t : PairState Label K) :
    cellOffset sys (exchangeSheets s) (exchangeSheets t) = cellOffset sys s t := by
  simp only [cellOffset,exchangeSheets,max_comm]

theorem exchange_childAt (sys : SubstitutionData Label K) (s : PairState Label K) (j k : ℕ) :
    childAt sys (exchangeSheets s) k j = (childAt sys s j k).map exchangeSheets := by
  simp only [childAt,exchangeSheets]
  cases ha : (sys.word s.plusLabel)[j]? <;>
    cases hb : (sys.word s.minusLabel)[k]? <;> rfl

theorem exchange_overlaps (sys : SubstitutionData Label K) (s : PairState Label K) :
    overlaps sys (exchangeSheets s) = overlaps sys s := by
  simp only [overlaps,exchangeSheets,Bool.and_comm]
  rfl

def pairedTerm (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) (j k : ℕ) : ℂ :=
  match childAt sys s j k with
  | none => 0
  | some t => if overlaps sys t then weight (cellOffset sys s t) * f t else 0

def pairedTransfer (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) : ℂ :=
  ∑ j ∈ Finset.range (sys.word s.plusLabel).length,
    ∑ k ∈ Finset.range (sys.word s.minusLabel).length, pairedTerm sys weight f s j k

theorem exchange_pairedTerm (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) (j k : ℕ) :
    pairedTerm sys weight f (exchangeSheets s) k j =
      pairedTerm sys weight (fun t => f (exchangeSheets t)) s j k := by
  unfold pairedTerm
  rw [exchange_childAt]
  cases hc : childAt sys s j k with
  | none => rfl
  | some t => simp [exchange_overlaps,exchange_cellOffset]

theorem exchange_pairedTransfer (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) :
    pairedTransfer sys weight f (exchangeSheets s) =
      pairedTransfer sys weight (fun t => f (exchangeSheets t)) s := by
  unfold pairedTransfer
  change (∑ k ∈ Finset.range (sys.word s.minusLabel).length,
    ∑ j ∈ Finset.range (sys.word s.plusLabel).length,
      pairedTerm sys weight f (exchangeSheets s) k j) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact exchange_pairedTerm sys weight f s j k

theorem pairedTerm_neg (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) (j k : ℕ) :
    pairedTerm sys weight (fun t => -f t) s j k = -pairedTerm sys weight f s j k := by
  unfold pairedTerm
  cases hc : childAt sys s j k with
  | none => simp
  | some t =>
    dsimp only
    split_ifs <;> simp [mul_neg]

theorem pairedTransfer_neg (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (s : PairState Label K) :
    pairedTransfer sys weight (fun t => -f t) s = -pairedTransfer sys weight f s := by
  simp only [pairedTransfer,pairedTerm_neg,Finset.sum_neg_distrib]

/-- The entire weighted operator preserves the odd sheet sector. Plugging
in an exponential weight gives the Fourier operator; no prefixes, edges,
or coincidence exits have been removed. -/
theorem pairedTransfer_preserves_odd (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (hodd : ∀ s, f (exchangeSheets s) = -f s)
    (s : PairState Label K) :
    pairedTransfer sys weight f (exchangeSheets s) = -pairedTransfer sys weight f s := by
  rw [exchange_pairedTransfer]
  simp_rw [hodd]
  exact pairedTransfer_neg sys weight f s

theorem pairedTransfer_preserves_even (sys : SubstitutionData Label K) (weight : K → ℂ)
    (f : PairState Label K → ℂ) (heven : ∀ s, f (exchangeSheets s) = f s)
    (s : PairState Label K) :
    pairedTransfer sys weight f (exchangeSheets s) = pairedTransfer sys weight f s := by
  rw [exchange_pairedTransfer]
  simp_rw [heven]

#print axioms exchange_cellOffset
#print axioms exchange_childAt
#print axioms exchange_pairedTerm
#print axioms exchange_pairedTransfer
#print axioms pairedTransfer_preserves_odd
#print axioms pairedTransfer_preserves_even

#print axioms exchange_separation
#print axioms exchange_overlap_iff
#print axioms exchange_legal_iff
#print axioms exchange_enumerated_iff
#print axioms negativeReturn
#print axioms exchangeLicensed

#print axioms retained_mass_full_iff_all_children
#print axioms full_child_mass
#print axioms enumerated_child_mass
#print axioms enumerated_children_nonempty
#print axioms enumeratedLicensedOfGeometry
#print axioms normaliseLicensed
#print axioms translated_source_images
#print axioms inflateLicensed
#print axioms enumeratedLicensed
#print axioms licensed_separation_mem
#print axioms fractional_offset_excludes_return_carrier
#print axioms paired_words_partition
#print axioms legal_indices
#print axioms mem_children_iff
#print axioms normalise_overlap_iff
#print axioms translate_legal_iff
#print axioms legal_child_separation
end PairedOccurrenceEnumeration
