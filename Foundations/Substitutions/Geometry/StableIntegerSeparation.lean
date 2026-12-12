import Foundations.Spectral.PowerBasisStableProjection
import Foundations.Substitutions.Dynamics.CoincidenceLemmas
import Foundations.Substitutions.Laws.Law
import Foundations.RelationPolynomialFacts

/-!
# The stable factor alone separates integer power-basis vectors when `β` is irrational

The stable realization projects along the Perron eigenvector `r`.  If two integer vectors
have the same stable image their difference is a real multiple of `r`; an integer vector on
the eigenline of the integer companion matrix forces `β` rational.  For an irreducible
relation of degree at least two, `β` is irrational, so no nonzero integer vector lies on
the line.  This is what carries point-separation when `β` is a unit and there are no finite
places.
-/

namespace Foundations.Substitutions.Geometry

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable Foundations.RootIsolation
open Foundations.Substitutions.Dynamics.CoincidenceLemmas

/-- For an irreducible relation of degree at least two, the principal root is irrational. -/
theorem greedyDomain_beta_irrational {rel : List ℤ} (D : GreedyMethodDomain rel)
    (hirr : Irreducible (quotientRelationPolynomial rel).toPolynomial)
    (hdeg : 2 ≤ rel.length) : Irrational D.β := by
  rintro ⟨q, hq⟩
  have hroot : (quotientRelationPolynomial rel).toPolynomial.eval₂ (algebraMap ℚ ℝ) D.β = 0 :=
    quotientRelationPolynomial_eval₂_zero_of_root rel D.β D.root
  have hq' : (algebraMap ℚ ℝ) q = D.β := by simpa using hq
  rw [← hq', Polynomial.eval₂_at_apply] at hroot
  have hzero : (quotientRelationPolynomial rel).toPolynomial.eval q = 0 :=
    (map_eq_zero (algebraMap ℚ ℝ)).mp hroot
  have hdvd : (Polynomial.X - Polynomial.C q) ∣ (quotientRelationPolynomial rel).toPolynomial :=
    Polynomial.dvd_iff_isRoot.mpr hzero
  have hassoc := Irreducible.associated_of_dvd (Polynomial.irreducible_X_sub_C q) hirr hdvd
  have hnat : (quotientRelationPolynomial rel).toPolynomial.natDegree = 1 := by
    rw [← Polynomial.natDegree_X_sub_C q]
    exact (Polynomial.natDegree_eq_of_degree_eq
      (Polynomial.degree_eq_degree_of_associated hassoc)).symm
  rw [quotientRelationPolynomial_natDegree] at hnat
  omega

/-- Equal stable images of integer vectors force equal vectors, for irrational `β`. -/
theorem powerBasisStableProjection_injective_on_integers {rel : List ℤ}
    (D : GreedyMethodDomain rel) (hlaw : GreedyMethod.InternalLaw rel)
    (hirr : Irrational D.β) (v w : Fin rel.length → ℤ)
    (h : powerBasisStableProjection D (fun i => (v i : ℝ)) =
      powerBasisStableProjection D (fun i => (w i : ℝ))) : v = w := by
  by_contra hne
  set u : Fin rel.length → ℤ := v - w with hu
  have hu0 : u ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu0 (funext hall)
  have hlin : powerBasisStableProjection D (fun j => (u j : ℝ)) = 0 := by
    have : (fun j => (u j : ℝ)) = (fun j => (v j : ℝ)) - (fun j => (w j : ℝ)) := by
      funext j; simp [hu]
    rw [this, map_sub, h, sub_self]
  -- u is a real multiple of the principal right eigenvector
  set c : ℝ := realEvaluation D.β (fun j => (u j : ℝ)) /
    realEvaluation D.β (principalRight D) with hc
  have hmult : (fun j => (u j : ℝ)) = c • principalRight D := by
    funext j
    have := congrFun hlin j
    simp only [powerBasisStableProjection, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    show (u j : ℝ) = c * principalRight D j
    rw [hc]
    linarith
  -- the integer companion matrix acts on u by β
  set M := betaCompanionMatrix (⟨rel.length, rel.map Neg.neg⟩ : ExactPowerBasisRing) with hM
  have hcast : realGreedyCompanion rel = M.map (fun z : ℤ => (z : ℝ)) := by
    ext a b
    simp [realGreedyCompanion, greedyBoundMatrix, hM]
  have heig : D.β * (u i : ℝ) = ((M.mulVec u) i : ℝ) := by
    have h1 : (realGreedyCompanion rel).mulVec (fun j => (u j : ℝ)) =
        D.β • (fun j => (u j : ℝ)) := by
      rw [hmult, Matrix.mulVec_smul, principalRight_eigen D, smul_comm]
    have h2 := congrFun h1 i
    rw [hcast] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (((M.mulVec u) i : ℤ) : ℝ) = (M.map (fun z : ℤ => (z : ℝ))).mulVec
        (fun j => (u j : ℝ)) i := by
      simp [Matrix.mulVec, dotProduct]
    rw [h3, h2]
  exact irrational_eigenvalue_has_no_integer_eigenvector M u D.β hirr i hi heig

end Foundations.Substitutions.Geometry
