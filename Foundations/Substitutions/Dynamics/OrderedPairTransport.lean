import Foundations.Substitutions.Dynamics.OrderedWordCarrier

/-!
# The second ordered-word carrier of actual prefix updates

Q(w)(i,j) counts ordered occurrence pairs, not just adjacent pairs.
Its substitution law retains the within-image contribution. For two words
with the SAME original counts those contributions cancel, and their ordered
pair difference evolves by the tensor-square action of ORIGINAL incidence.
This does not identify tensor-square memory with an extra original factor,
or assert that either word pair supplies an actual closed NC class.
-/
namespace Foundations.Substitutions.Dynamics.OrderedPairTransport

open OrderedWordCarrier
open Foundations.WordSubstitution

variable {A : Type*} [Fintype A] [DecidableEq A]

def outer (x y : A → ℚ) : Matrix A A ℚ := fun i j => x i*y j

def pairs : List A → Matrix A A ℚ
  | [] => 0
  | a::w => outer (counts [a]) (counts w)+pairs w

theorem counts_cons (a : A) (w : List A) :
    counts (a::w)=counts [a]+counts w := counts_append [a] w

theorem pairs_append (u v : List A) :
    pairs (u++v)=pairs u+pairs v+outer (counts u) (counts v) := by
  induction u with
  | nil => ext i j; simp [pairs,outer,counts,wordVector]
  | cons a u ih =>
    change outer (counts [a]) (counts (u++v))+pairs (u++v)=
      (outer (counts [a]) (counts u)+pairs u)+pairs v+outer (counts (a::u)) (counts v)
    rw [counts_append,ih,counts_cons a u]
    ext i j
    simp only [Matrix.add_apply,Pi.add_apply,outer]
    ring

/-- The symmetric part is already determined by original counts. -/
theorem pairs_symmetric_part (w : List A) (i j : A) :
    pairs w i j+pairs w j i=
      counts w i*counts w j-(if i=j then counts w i else 0) := by
  induction w with
  | nil => simp [pairs,counts,wordVector]
  | cons a w ih =>
    simp only [pairs,Matrix.add_apply,outer,counts_cons a w,Pi.add_apply]
    have hs (b : A) : counts [a] b=if b=a then 1 else 0 := by
      change ((wordVector [a] b : ℤ) : ℚ)=_
      rw [wordVector_singleton]
      simp [basisVector]
    rw [hs i,hs j]
    by_cases hij : i=j
    · subst j
      by_cases hi : i=a <;> simp only [hi,ite_true,ite_false] at ih ⊢ <;> nlinarith
    · by_cases hi : i=a
      · have hj : j≠a := fun h => hij (hi.trans h.symm)
        simp only [if_neg hij,if_pos hi,if_neg hj] at ih ⊢
        nlinarith
      · by_cases hj : j=a <;>
          simp only [if_neg hij,if_neg hi,hj,ite_true,ite_false] at ih ⊢ <;> nlinarith

/-- The first remaining order carrier is EXTERIOR-square, not an
arbitrary tensor-square mode: its beta-squared symmetric channel cancels. -/
theorem equal_count_difference_skew (u v : List A) (same : counts u=counts v)
    (i j : A) :
    (pairs u-pairs v) i j = -(pairs u-pairs v) j i := by
  have hu := pairs_symmetric_part u i j
  have hv := pairs_symmetric_part v i j
  rw [same] at hu
  simp only [Matrix.sub_apply]
  linarith

def tensorAction (σ : Substitution A) (Q : Matrix A A ℚ) : Matrix A A ℚ :=
  fun i j => ∑ a, ∑ b, Q a b*counts (σ a) i*counts (σ b) j

def imagePairs (σ : Substitution A) (x : A → ℚ) : Matrix A A ℚ :=
  fun i j => ∑ a, x a*pairs (σ a) i j

def imageMatrix (σ : Substitution A) : Matrix A A ℚ := fun i a => counts (σ a) i

/-- Matrix form of the tensor law, with the original incidence entries
written directly as exact image-letter counts. -/
theorem tensor_matrix (σ : Substitution A) (Q : Matrix A A ℚ) :
    tensorAction σ Q =
      imageMatrix σ * Q * (imageMatrix σ).transpose := by
  ext i j
  simp only [tensorAction,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,imageMatrix]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem tensor_original_incidence (σ : Substitution A) (Q : Matrix A A ℚ) :
    tensorAction σ Q =
      (incidenceMatrixInt σ).map (Int.castRingHom ℚ) * Q *
        ((incidenceMatrixInt σ).map (Int.castRingHom ℚ)).transpose := by
  rw [tensor_matrix]
  have hm : imageMatrix σ=
      (incidenceMatrixInt σ).map (Int.castRingHom ℚ) := by
    ext i a
    simp [imageMatrix,counts,wordVector,incidenceMatrixInt,incidenceMatrix,parikh]
  rw [hm]

theorem counts_substitute_sum (σ : Substitution A) (w : List A) (i : A) :
    counts (substituteWord σ w) i=∑ a, counts w a*counts (σ a) i := by
  induction w with
  | nil => simp [substituteWord,counts,wordVector]
  | cons a w ih =>
    change counts (σ a++substituteWord σ w) i=_
    rw [counts_append,counts_cons a w]
    simp only [Pi.add_apply,ih,add_mul,Finset.sum_add_distrib]
    congr 1
    simp [counts,wordVector,parikh,List.count_cons]

theorem tensor_outer (σ : Substitution A) (u v : List A) :
    tensorAction σ (outer (counts u) (counts v)) =
      outer (counts (substituteWord σ u)) (counts (substituteWord σ v)) := by
  ext i j
  simp only [tensorAction,outer,counts_substitute_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

theorem tensor_add (σ : Substitution A) (Q R : Matrix A A ℚ) :
    tensorAction σ (Q+R)=tensorAction σ Q+tensorAction σ R := by
  ext i j
  simp [tensorAction,add_mul,Finset.sum_add_distrib]

theorem tensor_sub (σ : Substitution A) (Q R : Matrix A A ℚ) :
    tensorAction σ (Q-R)=tensorAction σ Q-tensorAction σ R := by
  ext i j
  simp [tensorAction,sub_mul,Finset.sum_sub_distrib]

theorem imagePairs_add (σ : Substitution A) (x y : A → ℚ) :
    imagePairs σ (x+y)=imagePairs σ x+imagePairs σ y := by
  ext i j
  simp [imagePairs,add_mul,Finset.sum_add_distrib]

theorem imagePairs_singleton (σ : Substitution A) (a : A) :
    imagePairs σ (counts [a])=pairs (σ a) := by
  ext i j
  simp [imagePairs,counts,wordVector,parikh,List.count_cons]

theorem pairs_substitute (σ : Substitution A) (w : List A) :
    pairs (substituteWord σ w)=tensorAction σ (pairs w)+imagePairs σ (counts w) := by
  induction w with
  | nil => ext i j; simp [pairs,substituteWord,tensorAction,imagePairs,counts,wordVector]
  | cons a w ih =>
    change pairs (σ a++substituteWord σ w)=_
    rw [pairs_append,ih,pairs,tensor_add,tensor_outer,counts_cons,
      imagePairs_add,imagePairs_singleton]
    simp only [substituteWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    abel

/-- Equal original counts remove exactly the lower-degree source term. -/
theorem equal_count_difference (σ : Substitution A) (u v : List A)
    (same : counts u=counts v) :
    pairs (substituteWord σ u)-pairs (substituteWord σ v)=
      tensorAction σ (pairs u-pairs v) := by
  rw [pairs_substitute,pairs_substitute,same,tensor_sub]
  abel

/-- This is the ACTUAL affine prefix update, including its appended digit.
For equal-count histories the common digit's extra term cancels as well. -/
theorem prefix_difference (σ : Substitution A) (digit u v : List A)
    (same : counts u=counts v) :
    pairs (prefixUpdate σ digit u)-pairs (prefixUpdate σ digit v)=
      tensorAction σ (pairs u-pairs v) := by
  have hc : counts (substituteWord σ u)=counts (substituteWord σ v) := by
    rw [counts_substitute,counts_substitute,same]
  unfold prefixUpdate
  rw [pairs_append,pairs_append,hc]
  have he := equal_count_difference σ u v same
  ext i j
  have hij := congrFun (congrFun he i) j
  simp only [Matrix.add_apply,Matrix.sub_apply] at *
  linarith

end Foundations.Substitutions.Dynamics.OrderedPairTransport
