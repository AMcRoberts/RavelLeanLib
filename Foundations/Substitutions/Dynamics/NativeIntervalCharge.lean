import Foundations.Substitutions.Dynamics.NativeOriginalLift
import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration

/-! The ORIGINAL rational vector of an overlap interval, rather than its
separation. Exact full child-mass conservation lifts to incidence covariance
by the derived injectivity of the original length observation. -/
namespace PisotSpec

open PairedOccurrenceEnumeration
variable {n : ℕ}

theorem Lam_sub (ell : Fin n → ℝ) (D E : Fin n → ℚ) :
    Lam ell (D-E)=Lam ell D-Lam ell E := by
  simp [Lam,mul_sub,Finset.sum_sub_distrib]

theorem Lam_single (ell : Fin n → ℝ) (a : Fin n) : Lam ell (Pi.single a 1)=ell a := by
  simp only [Lam,Pi.single_apply]
  simp [apply_ite,Finset.sum_ite_eq']

noncomputable def maxLift (ell : Fin n → ℝ) (D E : Fin n → ℚ) : Fin n → ℚ :=
  if Lam ell D≤Lam ell E then E else D

noncomputable def minLift (ell : Fin n → ℝ) (D E : Fin n → ℚ) : Fin n → ℚ :=
  if Lam ell D≤Lam ell E then D else E

theorem Lam_maxLift (ell : Fin n → ℝ) (D E : Fin n → ℚ) :
    Lam ell (maxLift ell D E)=max (Lam ell D) (Lam ell E) := by
  unfold maxLift
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem Lam_minLift (ell : Fin n → ℝ) (D E : Fin n → ℚ) :
    Lam ell (minLift ell D E)=min (Lam ell D) (Lam ell E) := by
  unfold minLift
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem maxLift_add (ell : Fin n → ℝ) (D E Z : Fin n → ℚ) :
    maxLift ell (D+Z) (E+Z)=maxLift ell D E+Z := by
  simp only [maxLift,Lam_add,add_le_add_iff_right]
  split_ifs <;> rfl

theorem minLift_add (ell : Fin n → ℝ) (D E Z : Fin n → ℚ) :
    minLift ell (D+Z) (E+Z)=minLift ell D E+Z := by
  simp only [minLift,Lam_add,add_le_add_iff_right]
  split_ifs <;> rfl

noncomputable def intervalCharge (ell : Fin n → ℝ)
    (D : Fin n → ℚ) (a : Fin n) (E : Fin n → ℚ) (b : Fin n) : Fin n → ℚ :=
  maxLift ell 0 (minLift ell (D+Pi.single a 1) (E+Pi.single b 1)-maxLift ell D E)

/-- Changing the common origin does not change the original interval
vector. This equality retains labels and both endpoints. -/
theorem intervalCharge_translate (ell : Fin n → ℝ)
    (D : Fin n → ℚ) (a : Fin n) (E : Fin n → ℚ) (b : Fin n) (Z : Fin n → ℚ) :
    intervalCharge ell (D+Z) a (E+Z) b=intervalCharge ell D a E b := by
  have left : D+Z+Pi.single a 1=(D+Pi.single a 1)+Z := by abel
  have right : E+Z+Pi.single b 1=(E+Pi.single b 1)+Z := by abel
  unfold intervalCharge
  rw [left,right,minLift_add,maxLift_add]
  congr 1
  abel

theorem Lam_intervalCharge (ell : Fin n → ℝ)
    (D : Fin n → ℚ) (a : Fin n) (E : Fin n → ℚ) (b : Fin n) :
    Lam ell (intervalCharge ell D a E b)=
      intervalOverlap (Lam ell D) (Lam ell D+ell a) (Lam ell E) (Lam ell E+ell b) := by
  unfold intervalCharge intervalOverlap
  rw [Lam_maxLift,Lam_sub,Lam_minLift,Lam_maxLift,Lam_add,Lam_add,Lam_single,Lam_single]
  simp [Lam]

theorem intervalCharge_swap
    (ell : Fin n → ℝ) (faithful : Function.Injective (Lam ell))
    (D : Fin n → ℚ) (a : Fin n) (E : Fin n → ℚ) (b : Fin n) :
    intervalCharge ell D a E b=intervalCharge ell E b D a := by
  apply faithful
  rw [Lam_intervalCharge,Lam_intervalCharge]
  unfold intervalOverlap
  rw [min_comm (Lam ell E+ell b) (Lam ell D+ell a),max_comm (Lam ell E) (Lam ell D)]

noncomputable def originalIntervalCharge (ell : Fin n → ℝ) (v : OriginalOverlap n) :=
  intervalCharge ell 0 v.1 v.2.2 v.2.1

/-- Sheet exchange preserves observed interval mass in every factor
configuration. -/
theorem originalIntervalCharge_observed_exchange (ell : Fin n → ℝ)
    (v : OriginalOverlap n) :
    Lam ell (originalIntervalCharge ell (v.2.1, v.1, -v.2.2)) =
      Lam ell (originalIntervalCharge ell v) := by
  have translated := intervalCharge_translate ell 0 v.2.1 (-v.2.2) v.1 v.2.2
  simp only [zero_add, neg_add_cancel] at translated
  unfold originalIntervalCharge
  change Lam ell (intervalCharge ell 0 v.2.1 (-v.2.2) v.1) =
    Lam ell (intervalCharge ell 0 v.1 v.2.2 v.2.1)
  rw [← translated, Lam_intervalCharge, Lam_intervalCharge]
  unfold intervalOverlap
  rw [min_comm (Lam ell v.2.2 + ell v.2.1) (Lam ell 0 + ell v.1),
    max_comm (Lam ell v.2.2) (Lam ell 0)]

/-- The interval charge is invariant under sheet exchange. -/
theorem originalIntervalCharge_exchange
    (ell : Fin n → ℝ) (faithful : Function.Injective (Lam ell))
    (v : OriginalOverlap n) :
    originalIntervalCharge ell (v.2.1,v.1,-v.2.2)=originalIntervalCharge ell v := by
  have translated := intervalCharge_translate ell 0 v.2.1 (-v.2.2) v.1 v.2.2
  simp only [zero_add,neg_add_cancel] at translated
  unfold originalIntervalCharge
  change intervalCharge ell 0 v.2.1 (-v.2.2) v.1=intervalCharge ell 0 v.1 v.2.2 v.2.1
  rw [← translated]
  exact intervalCharge_swap ell faithful _ _ _ _

def nativeGeometry (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) :
    SubstitutionData (Fin n) ℝ := ⟨beta,sigma.img,ell⟩

noncomputable def nativePairState (ell : Fin n → ℝ) (v : OriginalOverlap n) :
    PairState (Fin n) ℝ := ⟨v.1,v.2.1,0,Lam ell v.2.2⟩

theorem Lam_originalIntervalCharge (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (v : OriginalOverlap n) :
    Lam ell (originalIntervalCharge ell v)=
      stateMass (nativeGeometry sigma beta ell) (nativePairState ell v) := by
  rw [originalIntervalCharge,Lam_intervalCharge]
  simp [stateMass,nativeGeometry,nativePairState,Lam]

theorem prefixOffset_eq_pos (ell : Fin n → ℝ) (w : List (Fin n)) (j : ℕ) :
    prefixOffset ell w j=Subst.pos ell w j := by
  induction w generalizing j with
  | nil => cases j <;> simp [prefixOffset,Subst.pos]
  | cons a w ih =>
    cases j with
    | zero => simp [prefixOffset,Subst.pos]
    | succ j => simp [prefixOffset,Subst.pos,ih]

noncomputable def rawIntervalCharge (sigma : Subst n) (ell : Fin n → ℝ)
    (v : OriginalOverlap n) (jk : ℕ × ℕ) : Fin n → ℚ :=
  match (sigma.img v.1)[jk.1]?, (sigma.img v.2.1)[jk.2]? with
  | some a, some b => intervalCharge ell (wordCounts ((sigma.img v.1).take jk.1)) a
      ((sigma.mat.map (Int.castRingHom ℚ)).mulVec v.2.2+
        wordCounts ((sigma.img v.2.1).take jk.2)) b
  | _, _ => 0

theorem Lam_rawIntervalCharge (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (v : OriginalOverlap n) (jk : ℕ × ℕ) :
    Lam ell (rawIntervalCharge sigma ell v jk)=
      rawChildMass (nativeGeometry sigma beta ell) (nativePairState ell v) jk := by
  unfold rawIntervalCharge rawChildMass childAt
  cases ha : (sigma.img v.1)[jk.1]? with
  | none => simp [nativeGeometry,nativePairState,ha,Lam]
  | some a =>
    cases hb : (sigma.img v.2.1)[jk.2]? with
    | none => simp [nativeGeometry,nativePairState,ha,hb,Lam]
    | some b =>
      simp only [nativeGeometry,nativePairState,ha,hb]
      rw [Lam_intervalCharge,Lam_add,Lam_mulVec sigma.mat beta ell lengths.2,
        Lam_wordCounts,Lam_wordCounts]
      simp [stateMass,prefixOffset_eq_pos,Subst.pos]

/-- The absolute indexed child cell and the normalized original child
have the SAME interval vector. No target multiplicity is merged. -/
theorem rawIntervalCharge_normalize (sigma : Subst n) (ell : Fin n → ℝ)
    (v : OriginalOverlap n) (j k : ℕ)
    (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length) :
    rawIntervalCharge sigma ell v (j,k)=
      originalIntervalCharge ell (originalChild sigma v j k hj hk) := by
  simp only [rawIntervalCharge,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk]
  let P := wordCounts ((sigma.img v.1).take j)
  let Q := (sigma.mat.map (Int.castRingHom ℚ)).mulVec v.2.2+
    wordCounts ((sigma.img v.2.1).take k)
  have translated := intervalCharge_translate ell 0 (sigma.img v.1)[j]
    (Q-P) (sigma.img v.2.1)[k] P
  simp only [zero_add,sub_add_cancel] at translated
  change intervalCharge ell P _ Q _=intervalCharge ell 0 _ (Q+(-1 : ℚ) • P) _
  simpa only [originalChild,neg_one_smul,sub_eq_add_neg] using translated

theorem originalIntervalCharge_nonzero (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (v : OriginalOverlap n)
    (legal : Subst.IsOverlap ell (originalProjection ell v)) :
    originalIntervalCharge ell v≠0 := by
  have geometric : InteriorOverlap (nativeGeometry sigma beta ell) (nativePairState ell v) := by
    dsimp only [InteriorOverlap,nativeGeometry,nativePairState]
    change Lam ell v.2.2<ell v.1 ∧ -ell v.2.1<Lam ell v.2.2 at legal
    constructor <;> linarith [legal.1,legal.2]
  have positive := overlap_mass_positive (nativeGeometry sigma beta ell) lengths.1
    (nativePairState ell v) geometric
  rw [← Lam_originalIntervalCharge sigma beta ell v] at positive
  intro zero
  simp [zero,Lam] at positive

/-- A legal overlap has POSITIVE observed interval mass. -/
theorem originalIntervalCharge_observed_pos (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (v : OriginalOverlap n)
    (legal : Subst.IsOverlap ell (originalProjection ell v)) :
    0 < Lam ell (originalIntervalCharge ell v) := by
  have geometric : InteriorOverlap (nativeGeometry sigma beta ell) (nativePairState ell v) := by
    dsimp only [InteriorOverlap,nativeGeometry,nativePairState]
    change Lam ell v.2.2<ell v.1 ∧ -ell v.2.1<Lam ell v.2.2 at legal
    constructor <;> linarith [legal.1,legal.2]
  have positive := overlap_mass_positive (nativeGeometry sigma beta ell) lengths.1
    (nativePairState ell v) geometric
  rwa [← Lam_originalIntervalCharge sigma beta ell v] at positive

/-- Zero physical overlap is an observation in the length quotient,
independently of the additional original factors. -/
theorem originalIntervalCharge_observed_zero_of_nonoverlap (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (v : OriginalOverlap n)
    (notOverlap : ¬Subst.IsOverlap ell (originalProjection ell v)) :
    Lam ell (originalIntervalCharge ell v) = 0 := by
  have no : ¬InteriorOverlap (nativeGeometry sigma beta ell) (nativePairState ell v) := by
    intro geometric
    apply notOverlap
    dsimp only [InteriorOverlap,nativeGeometry,nativePairState] at geometric
    change Lam ell v.2.2<ell v.1 ∧ -ell v.2.1<Lam ell v.2.2
    constructor <;> linarith [geometric.1,geometric.2]
  rw [Lam_originalIntervalCharge sigma beta ell]
  exact nonoverlap_mass_zero (nativeGeometry sigma beta ell) (nativePairState ell v) no

/-- Removing a genuinely nonoverlapping cell loses the ZERO original
vector. This does not remove any coincidence or positive-mass exit. -/
theorem originalIntervalCharge_zero_of_nonoverlap (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (faithful : Function.Injective (Lam ell))
    (v : OriginalOverlap n) (notOverlap : ¬Subst.IsOverlap ell (originalProjection ell v)) :
    originalIntervalCharge ell v=0 := by
  apply faithful
  simpa [Lam] using originalIntervalCharge_observed_zero_of_nonoverlap sigma beta ell v notOverlap

theorem Lam_list_sum (ell : Fin n → ℝ) (xs : List (Fin n → ℚ)) :
    Lam ell xs.sum=(xs.map (Lam ell)).sum := by
  induction xs with
  | nil => simp [Lam]
  | cons D xs ih => simp only [List.sum_cons,List.map_cons,Lam_add,ih]

theorem native_geometry_lengths (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (a : Fin n) :
    wordLength ell (sigma.img a)=beta*ell a := by
  have counts : wordCounts (sigma.img a)=
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (Pi.single a 1) := by
    funext b
    simp [wordCounts,Matrix.mulVec,dotProduct,Subst.mat,Matrix.map_apply,Pi.single_apply]
  have mass := Lam_mulVec sigma.mat beta ell lengths.2 (Pi.single a 1)
  rw [← counts,Lam_wordCounts,Lam_single] at mass
  have word (w : List (Fin n)) : wordLength ell w=(w.map ell).sum := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [wordLength,ih]
  rw [word]
  exact mass

/-- Complete native interval conservation holds after length
observation for every original substitution. -/
theorem original_interval_conservation_observed (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0 ≤ beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (v : OriginalOverlap n) :
    Lam ell ((allIndexPairs (nativeGeometry sigma beta ell) (nativePairState ell v)).map
      (rawIntervalCharge sigma ell v)).sum =
        beta * Lam ell (originalIntervalCharge ell v) := by
  rw [Lam_list_sum,List.map_map,Lam_originalIntervalCharge sigma beta]
  simp only [Function.comp_def]
  simp_rw [Lam_rawIntervalCharge sigma beta ell lengths]
  rw [raw_sum_eq_word_sum]
  exact full_child_mass (nativeGeometry sigma beta ell) (fun a => (lengths.1 a).le)
    beta_nonnegative (native_geometry_lengths sigma beta ell lengths) (nativePairState ell v)

/-- Every indexed pair is retained; invalid and zero-overlap cells
contribute zero mass. Injectivity forces the full ORIGINAL vector identity.
This is the first incidence copy, not an extra original factor. -/
theorem original_interval_conservation (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (faithful : Function.Injective (Lam ell)) (v : OriginalOverlap n) :
    ((allIndexPairs (nativeGeometry sigma beta ell) (nativePairState ell v)).map
      (rawIntervalCharge sigma ell v)).sum =
        (sigma.mat.map (Int.castRingHom ℚ)).mulVec (originalIntervalCharge ell v) := by
  apply faithful
  rw [Lam_mulVec sigma.mat beta ell lengths.2]
  exact original_interval_conservation_observed sigma beta beta_nonnegative ell lengths v

end PisotSpec
