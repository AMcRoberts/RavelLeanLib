import Foundations.Substitutions.FinAlphabetTable
import Foundations.Substitutions.Geometry.GammaLastChildDescent
import Foundations.Substitutions.Geometry.WeightedPowerBasisStable
import Foundations.Substitutions.GreedyOrbitConstruction
import Foundations.RelationPolynomialFacts
import Foundations.Substitutions.UniformSourceLanguage

/-!
# Source data: a substitution over an irreducible Pisot relation

The data every geometric/adelic stage of the source pipeline consumes, for an
arbitrary substitution:

* an irreducible Pisot relation `rel` (`InternalLaw`) with its embedding data
  (`domain`: the dominant root `β`, the complex embeddings, contraction of the
  other conjugates), giving the exact power-basis ring `ℤ[β]`;
* a substitution `σ` on `Fin N`;
* integer power-basis weights `v_a ∈ ℤ[β]` with `β v_a = Σ_{b ∈ σ(a)} v_b`;
* non-erasure, a Perron datum and the expanding (Perron) realization;
* one checked finite source-language artifact producing the Γ-carrier return condition.

The input contains the original substitution directly. Every source uses the same
return-data check; no source-family conversion or implicit source coercion is used.
-/

namespace Foundations.Substitutions

open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry

/-- A substitution over an irreducible Pisot relation, with power-basis weights. -/
structure SourceData where
  rel : List ℤ
  law : GreedyMethod.InternalLaw rel
  domain : GreedyMethodDomain rel
  N : ℕ
  N_pos : 0 < N
  sigma : Substitution (Fin N)
  weight : Fin N → ZVector
  weightTransport : ExactWeightTransportValid ⟨rel.length, rel.map Neg.neg⟩ sigma weight
  nonErasing : NonErasing sigma
  perronData : PerronData sigma
  expanding : ExactGamma.QNativeExpandingRealization ⟨rel.length, rel.map Neg.neg⟩ perronData
    (finAlphabetTable N) weight
  /-- Depth found by the uniform source-language return-data search. -/
  returnDepth : ℕ
  /-- Acceptance is an exact finite check on the original substitution word. -/
  returnChecked : UniformSourceLanguage.returnCheck sigma ⟨0,N_pos⟩ returnDepth = true
  /-- `β` is the expansion of `σ`: the Perron eigenvalue is the relation's dominant root. -/
  lam_eq : perronData.lam = domain.β

namespace SourceData

variable (D : SourceData)

/-- The exact power-basis ring `ℤ[β]` of the relation. -/
abbrev ring : ExactPowerBasisRing := ⟨D.rel.length, D.rel.map Neg.neg⟩

theorem pos : 0 < D.rel.length := D.domain.pos

theorem rel0_ne : D.rel.getD 0 0 ≠ 0 := by
  obtain ⟨hirr, β, hβ, hroot, _⟩ := D.law
  exact Foundations.RootIsolation.relation_constant_ne_zero_of_irreducible_root_gt_one
    D.rel hirr β hβ hroot

theorem rel0_neg_ne : zcoeff (D.rel.map Neg.neg) 0 ≠ 0 := by
  have h0 := D.pos
  intro h
  apply D.rel0_ne
  have hget : zcoeff (D.rel.map Neg.neg) 0 = -(D.rel.getD 0 0) := by
    change (D.rel.map Neg.neg).getD 0 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using h0), List.getElem_map,
      List.getD_eq_getElem _ _ h0]
  rw [hget] at h
  omega

/-- Prefix-return closure is DERIVED from the common checked source artifact,
not supplied as a family-specific proof. -/
theorem prefixReturns : GammaLastChild.PrefixReturns D.sigma (finAlphabetTable D.N) :=
  UniformSourceLanguage.prefixReturns_of_returnCheck D.sigma (finAlphabetTable D.N)
    ⟨0,D.N_pos⟩ D.returnDepth D.returnChecked

/-- The anchored Γ-descent certificate of the source (last-child gap doubling). -/
noncomputable def gammaDescent :
    ExactGamma.ExactGammaDescent D.ring D.sigma (finAlphabetTable D.N) D.weight D.perronData
      D.expanding (GammaLastChild.gammaDual D.sigma D.ring (finAlphabetTable D.N) D.weight
        D.perronData D.expanding)
      (GammaLastChild.anchorFaces D.sigma D.ring (finAlphabetTable D.N) D.weight D.perronData
        D.expanding (GammaLastChild.anchorLetters D.sigma)) :=
  GammaLastChild.canonicalGammaDescent D.sigma D.ring (finAlphabetTable D.N) D.weight
    D.perronData D.expanding D.nonErasing D.weightTransport D.prefixReturns

/-- The basis vector `e_i` of the rational power-basis carrier. -/
def basisQ (i : Fin D.rel.length) : QCoordinateState D.ring.rank := Pi.single i 1

theorem rationalBetaMul_basisQ (i : ℕ) (hi : i + 1 < D.rel.length) :
    rationalBetaMul D.ring (D.basisQ ⟨i, by omega⟩) = D.basisQ ⟨i + 1, hi⟩ := by
  have hrk : D.ring.rank = D.rel.length := rfl
  have hlast : qcoeff (D.basisQ ⟨i, by omega⟩) (D.ring.rank - 1) = 0 := by
    unfold qcoeff
    rw [dif_pos (by omega)]
    simp only [basisQ, Pi.single_apply, Fin.ext_iff]
    rw [if_neg (by change ¬ (D.rel.length - 1 = i); omega)]
  have hprev : ∀ k : ℕ, qcoeff (D.basisQ ⟨i, by omega⟩) k = if k = i then 1 else 0 := by
    intro k
    unfold qcoeff
    split_ifs with h1 h2 h2
    · subst h2; simp [basisQ]
    · simp only [basisQ, Pi.single_apply, Fin.ext_iff]; rw [if_neg h2]
    · exact absurd (h2 ▸ (by omega : i < D.ring.rank)) h1
    · rfl
  funext j
  simp only [rationalBetaMul]
  rw [hlast, zero_mul, sub_zero]
  simp only [basisQ, Pi.single_apply, Fin.ext_iff]
  by_cases hj : j.1 = 0
  · rw [if_pos hj, if_neg (by omega)]
  · rw [if_neg hj]
    have := hprev (j.1 - 1)
    simp only [basisQ] at this
    rw [this]
    by_cases h : j.1 - 1 = i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

/-- **The expanding value is a scalar multiple of evaluation at `β`.** -/
theorem expanding_value_eq :
    ∃ c : ℝ, ∀ q : QCoordinateState D.rel.length,
      D.expanding.value q = c * Foundations.Spectral.RationalLyapunov.realEvaluation D.domain.β
        (fun i => (q i : ℝ)) := by
  refine ⟨D.expanding.value (D.basisQ ⟨0, D.pos⟩), fun q => ?_⟩
  have hb : ∀ i : Fin D.rel.length,
      D.expanding.value (D.basisQ i) = D.domain.β ^ i.val * D.expanding.value (D.basisQ ⟨0, D.pos⟩) := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← D.rationalBetaMul_basisQ i hi, D.expanding.beta, D.lam_eq, ih (by omega), pow_succ]
      ring
  have hq : q = ∑ i, q i • D.basisQ i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [basisQ]
    · intro k _ hk
      simp [basisQ, Ne.symm hk]
    · simp
  have hv : D.expanding.value q = ∑ i, (q i : ℝ) * D.expanding.value (D.basisQ i) := by
    conv_lhs => rw [hq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul_of_tower, Rat.smul_def]
  rw [hv, Foundations.Spectral.RationalLyapunov.realEvaluation, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb]
  ring

/-- **`1, β, …, β^{n-1}` are `ℚ`-linearly independent**: the relation polynomial is irreducible
of degree `n` with root `β`, hence it is the minimal polynomial of `β`. -/
theorem evaluation_rat_injective (q : Fin D.rel.length → ℚ)
    (h : ∑ i, (q i : ℝ) * D.domain.β ^ i.val = 0) : q = 0 := by
  classical
  set P := (Foundations.RootIsolation.quotientRelationPolynomial D.rel).toPolynomial with hP
  have hmon : P.Monic := Foundations.RootIsolation.quotientRelationPolynomial_monic D.rel
  have hdeg : P.natDegree = D.rel.length :=
    Foundations.RootIsolation.quotientRelationPolynomial_natDegree D.rel
  have hroot : Polynomial.aeval D.domain.β P = 0 := by
    rw [Polynomial.aeval_def]
    exact Foundations.RootIsolation.quotientRelationPolynomial_eval₂_zero_of_root _ _
      D.domain.root
  have hmin : minpoly ℚ D.domain.β = P :=
    (minpoly.eq_of_irreducible_of_monic D.law.1 hroot hmon).symm
  set Q : Polynomial ℚ := ∑ i : Fin D.rel.length, Polynomial.C (q i) * Polynomial.X ^ i.val
    with hQdef
  have hQ : Polynomial.aeval D.domain.β Q = 0 := by
    simp only [hQdef, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      eq_ratCast]
    exact h
  have hdvd : P ∣ Q := hmin ▸ minpoly.dvd ℚ _ hQ
  have hQdeg : Q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact Polynomial.degree_sum_fin_lt q
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hQdeg
  funext i
  have hc := congrArg (fun f => f.coeff i.val) hQ0
  simp only [hQdef, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (fun h => hj (Fin.ext h).symm), mul_zero])
    (by simp), if_pos rfl, mul_one] at hc
  exact hc

end SourceData

end Foundations.Substitutions
