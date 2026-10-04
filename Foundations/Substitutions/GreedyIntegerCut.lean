import Foundations.Substitutions.GreedyParryBridge
import Foundations.Substitutions.Laws.Law
import Foundations.RelationPolynomialFacts

/-!
# Integer vectors and real values agree for an irreducible relation

For an irreducible relation polynomial with root `β`, evaluation at `β` is
injective on integer power-basis vectors: the powers `1, β, …, β^{n-1}` are
linearly independent over `ℚ`, because the minimal polynomial of `β` is the
relation polynomial, of degree `n`. So the real states of the greedy orbit
repeat exactly when the integer vectors do.
-/

namespace Foundations.Substitutions

open Foundations.RootIsolation Polynomial

/-- **Evaluation at a root of an irreducible relation polynomial is injective
on integer power-basis vectors.** -/
theorem greedyRealEval_injective (rel : List ℤ)
    (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial)
    (β : ℝ)
    (hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) β = 0) :
    Function.Injective (fun v : Fin rel.length → ℤ => greedyRealEval v β) := by
  intro v w hvw
  set P := (quotientRelationPolynomial rel).toPolynomial with hP
  have hmonic : P.Monic := quotientRelationPolynomial_monic rel
  have hdeg : P.natDegree = rel.length := quotientRelationPolynomial_natDegree rel
  have haeval : aeval β P = 0 := by rw [aeval_def]; exact hroot
  have hmin : P = minpoly ℚ β := minpoly.eq_of_irreducible_of_monic hirr haeval hmonic
  -- the difference polynomial
  let q : ℚ[X] := ∑ i : Fin rel.length, C (((v i : ℤ) - (w i : ℤ) : ℤ) : ℚ) * X ^ (i : ℕ)
  have hq0 : aeval β q = 0 := by
    have : aeval β q = ∑ i : Fin rel.length, ((v i : ℝ) - (w i : ℝ)) * β ^ (i : ℕ) := by
      simp [q, map_sum]
    rw [this]
    have h2 : greedyRealEval v β = greedyRealEval w β := hvw
    unfold greedyRealEval at h2
    simp only [sub_mul, Finset.sum_sub_distrib, h2, sub_self]
  have hdvd : P ∣ q := by rw [hmin]; exact minpoly.dvd ℚ β hq0
  have hn : 0 < rel.length := by rw [← hdeg]; exact hirr.natDegree_pos
  have hlt : q.degree < P.degree := by
    rw [degree_eq_natDegree hmonic.ne_zero, hdeg]
    exact degree_sum_fin_lt _
  have hq : q = 0 := eq_zero_of_dvd_of_degree_lt hdvd hlt
  funext i
  have hc := congrArg (fun r : ℚ[X] => r.coeff (i : ℕ)) hq
  simp only [q, finset_sum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · have h : (v i : ℚ) = (w i : ℚ) := by simpa [sub_eq_zero] using hc
    exact_mod_cast h
  · intro j _ hji
    have : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h.symm)
    simp [this]
  · simp

section IntegerCut

variable {rel : List ℤ} (D : GreedyMethodDomain rel)

/-- The integer power-basis vector of the greedy orbit at step `k`. -/
noncomputable def greedyVec (k : ℕ) : Fin rel.length → ℤ := greedyOrbit rel D.pos D.β k

theorem greedyVec_eval (k : ℕ) :
    greedyRealEval (greedyVec D k) D.β = ParryReturn.greedyState D k := rfl

/-- **The integer-vector cut agrees with the real-state cut for an irreducible
relation.** At the first zero the integer vector is zero; at the first repeat it
equals the earlier vector; before the cut the vectors are nonzero and pairwise
distinct. -/
theorem greedyVec_cut
    (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial) :
    (ParryReturn.greedyWrap D = none → greedyVec D (ParryReturn.greedyCut D) = 0) ∧
    (∀ m, ParryReturn.greedyWrap D = some m →
      m < ParryReturn.greedyCut D ∧
        greedyVec D (ParryReturn.greedyCut D) = greedyVec D m) ∧
    (∀ k, k < ParryReturn.greedyCut D → greedyVec D k ≠ 0) ∧
    (∀ i j, i < ParryReturn.greedyCut D → j < ParryReturn.greedyCut D →
      greedyVec D i = greedyVec D j → i = j) := by
  have hroot := quotientRelationPolynomial_eval₂_zero_of_root (K := ℝ) rel D.β D.root
  have hinj := greedyRealEval_injective rel hirr D.β hroot
  have hzero : greedyRealEval (0 : Fin rel.length → ℤ) D.β = 0 := by
    simp [greedyRealEval]
  let O := ParryReturn.greedyCanonicalOrbit D
  refine ⟨fun hw => ?_, fun m hw => ?_, fun k hk h0 => ?_, fun i j hi hj hij => ?_⟩
  · apply hinj
    show greedyRealEval (greedyVec D _) D.β = greedyRealEval 0 D.β
    rw [hzero]; exact O.finite hw
  · obtain ⟨hm, hs⟩ := O.periodic m hw
    refine ⟨hm, hinj ?_⟩
    show greedyRealEval (greedyVec D _) D.β = greedyRealEval (greedyVec D m) D.β
    exact hs
  · have hp := O.positive k hk
    have : greedyRealEval (greedyVec D k) D.β = 0 := by rw [h0]; exact hzero
    exact absurd this (ne_of_gt hp)
  · exact O.distinct i j hi hj (by
      have := congrArg (fun v => greedyRealEval v D.β) hij
      exact this)

end IntegerCut

end Foundations.Substitutions
