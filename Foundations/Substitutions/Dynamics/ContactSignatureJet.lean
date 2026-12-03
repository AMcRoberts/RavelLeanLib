import Foundations.Substitutions.Dynamics.SubstitutionMagnusCut

/-!
# Contact-relative derivatives of the native ordered signature

Raw higher signature coefficients need not vanish at coincidence. We instead
differentiate at the marked current letters, retain the GLOBAL return, and
remove the common-origin term explicitly. The resulting two jets detect
integer contact coincidence uniformly at order two. They are not assumed
to lie in the homogeneous Lie carrier of the preceding decay theorem.
-/
namespace Foundations.Substitutions.Dynamics.ContactSignatureJet

open ContactTheory
open SubstitutionMagnus

variable {A : Type*} [Fintype A] [DecidableEq A]

def outer (x y : A → ℤ) : Matrix A A ℤ := fun i j => x i*y j

def pairMatrix (w : List A) : Matrix A A ℤ := fun i j => orderedPair w i j

def marker (a : A) : A → ℤ := Pi.single a 1

def defect (plus minus : List A) (globalReturn : A → ℤ) : A → ℤ :=
  pv minus-pv plus-globalReturn

def firstJet (plusLabel minusLabel : A) : A → ℤ :=
  marker minusLabel-marker plusLabel

def relativeArea (plus minus : List A) (globalReturn : A → ℤ) : Matrix A A ℤ :=
  pairMatrix minus-pairMatrix plus-outer globalReturn (pv plus)

def areaIncrement (plus minus : List A) (globalReturn : A → ℤ)
    (plusLabel minusLabel : A) : Matrix A A ℤ :=
  relativeArea (plus++[plusLabel]) (minus++[minusLabel]) globalReturn-
    relativeArea plus minus globalReturn

def secondJet (plus minus : List A) (globalReturn : A → ℤ)
    (plusLabel minusLabel : A) : Matrix A A ℤ :=
  areaIncrement plus minus globalReturn plusLabel minusLabel-
    outer (pv plus+globalReturn) (firstJet plusLabel minusLabel)

theorem pairMatrix_append_marker (w : List A) (a : A) :
    pairMatrix (w++[a])=pairMatrix w+outer (pv w) (marker a) := by
  ext i j
  rw [pairMatrix,orderedPair_append]
  simp only [orderedPair,List.count_nil,Nat.cast_zero,zero_add,
    ite_self,add_zero,Matrix.add_apply,outer,marker,Pi.single_apply,pv,List.count_cons]
  by_cases h : a=j
  · subst j
    simp [pairMatrix]
  · simp [h,Ne.symm h,pairMatrix]

theorem pv_append_marker (w : List A) (a : A) :
    pv (w++[a])=pv w+marker a := by
  rw [pv_append]
  have hs : pv [a]=marker a := by simpa [marker] using pv_cons a []
  rw [hs]

/-- The exact origin correction leaves only the original local defect
and the marked minus letter. No word-order history is presumed zero. -/
theorem secondJet_eq (plus minus : List A) (globalReturn : A → ℤ)
    (plusLabel minusLabel : A) :
    secondJet plus minus globalReturn plusLabel minusLabel=
      outer (defect plus minus globalReturn) (marker minusLabel) := by
  unfold secondJet areaIncrement relativeArea
  rw [pairMatrix_append_marker,pairMatrix_append_marker,pv_append_marker]
  ext i j
  simp only [outer,defect,firstJet,Matrix.sub_apply,Matrix.add_apply,
    Pi.sub_apply,Pi.add_apply]
  ring

theorem firstJet_zero_iff (a b : A) : firstJet a b=0 ↔ a=b := by
  constructor
  · intro h
    by_contra different
    have hi := congrFun h b
    simp [firstJet,marker,Ne.symm different] at hi
  · rintro rfl
    exact sub_self _

theorem outer_marker_zero_iff (D : A → ℤ) (b : A) :
    outer D (marker b)=0 ↔ D=0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun Q : Matrix A A ℤ => Q i b) h
    simpa [outer,marker] using hi
  · rintro rfl
    ext i j
    simp [outer]

/-- A nonzero marked displacement jet is NOT a skew/Lie second-order
current. Applying the skew-carrier decay theorem to it would be invalid. -/
theorem outer_marker_skew_iff (D : A → ℤ) (b : A) :
    (∀ i j, outer D (marker b) i j= -outer D (marker b) j i) ↔ D=0 := by
  constructor
  · intro skew
    ext i
    have hi := skew i b
    by_cases same : i=b
    · subst i
      simp only [outer,marker,Pi.single_eq_same,mul_one] at hi
      change D b=0
      omega
    · simpa [outer,marker,same] using hi
  · rintro rfl
    intro i j
    simp [outer]

theorem contact_iff_jets_zero (plus minus : List A) (globalReturn : A → ℤ)
    (a b : A) :
    (firstJet a b=0 ∧ secondJet plus minus globalReturn a b=0) ↔
      (a=b ∧ defect plus minus globalReturn=0) := by
  rw [firstJet_zero_iff,secondJet_eq,outer_marker_zero_iff]

/-- Simultaneously moving the two count origins does not change the
centered jet. The GLOBAL return remains a separate fixed quantity. -/
theorem common_origin_invariant (plus minus globalReturn shift : A → ℤ) (b : A) :
    outer ((minus+shift)-(plus+shift)-globalReturn) (marker b)=
      outer (minus-plus-globalReturn) (marker b) := by
  congr 1
  abel

/-- The integer detector has a uniform gap. It cannot tend to zero while
remaining nonzero, unlike a rescaled higher history coefficient. -/
theorem nonzero_integer_square_ge_one {n : ℤ} (nonzero : n≠0) : 1≤n^2 := by
  have h : n≤ -1 ∨ 1≤n := by omega
  rcases h with h | h <;> nlinarith

section Energy

def squareMass (x : A → ℤ) : ℤ := ∑ i, (x i)^2

def energy (D : A → ℤ) (a b : A) : ℤ := squareMass D+squareMass (firstJet a b)

theorem squareMass_nonneg (x : A → ℤ) : 0 ≤ squareMass x :=
  Finset.sum_nonneg (fun i hi => sq_nonneg _)

theorem square_le_squareMass (x : A → ℤ) (i : A) : (x i)^2 ≤ squareMass x :=
  Finset.single_le_sum (fun j hj => sq_nonneg _) (Finset.mem_univ i)

theorem squareMass_zero_iff (x : A → ℤ) : squareMass x=0 ↔ x=0 := by
  constructor
  · intro zero
    ext i
    have hi := square_le_squareMass x i
    rw [zero] at hi
    change x i=0
    nlinarith [sq_nonneg (x i)]
  · rintro rfl
    simp [squareMass]

theorem energy_nonneg (D : A → ℤ) (a b : A) : 0≤energy D a b :=
  add_nonneg (squareMass_nonneg D) (squareMass_nonneg _)

theorem energy_zero_iff (D : A → ℤ) (a b : A) :
    energy D a b=0 ↔ a=b ∧ D=0 := by
  constructor
  · intro zero
    have hD := squareMass_nonneg D
    have hJ := squareMass_nonneg (firstJet a b)
    change squareMass D+squareMass (firstJet a b)=0 at zero
    have hd : squareMass D=0 := by omega
    have hj : squareMass (firstJet a b)=0 := by omega
    exact ⟨(firstJet_zero_iff a b).mp ((squareMass_zero_iff _).mp hj),
      (squareMass_zero_iff _).mp hd⟩
  · rintro ⟨rfl,rfl⟩
    simp [energy,firstJet,squareMass]

theorem energy_ge_one_of_noncontact (D : A → ℤ) (a b : A)
    (noncontact : ¬ (a=b ∧ D=0)) : 1≤energy D a b := by
  have nonnegative := energy_nonneg D a b
  have nonzero : energy D a b≠0 := fun h => noncontact ((energy_zero_iff D a b).mp h)
  omega

/-- Every affine source digit is kept in the exact quadratic balance.
Dropping its work/injection terms is not a valid decay argument. -/
theorem squareMass_affine (x digit : A → ℤ) :
    squareMass (x+digit)=squareMass x+2*(∑ i, x i*digit i)+squareMass digit := by
  unfold squareMass
  simp only [Pi.add_apply,add_sq,Finset.sum_add_distrib,Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  ring

end Energy

end Foundations.Substitutions.Dynamics.ContactSignatureJet
