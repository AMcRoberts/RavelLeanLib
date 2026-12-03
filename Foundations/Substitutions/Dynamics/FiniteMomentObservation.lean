import Mathlib

/-!
# Finite observability of exact moment dynamics

A linear readout of a finite matrix orbit is identically zero precisely
when its first dimension-many values vanish. The proof explicitly reduces
powers modulo the characteristic polynomial. A quadratic readout is then
linearized on the synchronized tensor square. No positivity, invertibility,
unit, spectral splitting, or conjecture is assumed.
-/
namespace Foundations.Substitutions.Dynamics.FiniteMomentObservation

open Polynomial

variable {R J : Type*} [CommRing R] [Nontrivial R] [Fintype J] [DecidableEq J]

theorem polynomial_readout_zero (M : Matrix J J R)
    (readout : Matrix J J R →ₗ[R] R)
    (initial : ∀ n < Fintype.card J, readout (M^n)=0)
    (p : R[X]) (small : p.degree < (Fintype.card J : WithBot ℕ)) :
    readout (aeval M p)=0 := by
  rw [← Polynomial.sum_monomial_eq p,Polynomial.sum_def]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro n member
  have hn : n < Fintype.card J := by
    have h := (le_degree_of_ne_zero (Polynomial.mem_support_iff.mp member)).trans_lt small
    exact_mod_cast h
  rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
    initial n hn,smul_zero]

theorem matrix_readout_zero_iff (M : Matrix J J R) (readout : Matrix J J R →ₗ[R] R) :
    (∀ n, readout (M^n)=0) ↔
      (∀ n < Fintype.card J, readout (M^n)=0) := by
  refine ⟨fun h n hn => h n,?_⟩
  intro initial n
  rw [Matrix.pow_eq_aeval_mod_charpoly]
  apply polynomial_readout_zero M readout initial
  simpa only [Matrix.charpoly_degree_eq_dim] using
    degree_modByMonic_lt ((X : R[X])^n) (Matrix.charpoly_monic M)

def orbitReadout (readout : (J → R) →ₗ[R] R) (initial : J → R) :
    Matrix J J R →ₗ[R] R where
  toFun M := readout (M.mulVec initial)
  map_add' M N := by simp [Matrix.add_mulVec]
  map_smul' c M := by simp [Matrix.smul_mulVec]

theorem orbit_readout_zero_iff (M : Matrix J J R) (readout : (J → R) →ₗ[R] R)
    (initial : J → R) :
    (∀ n, readout ((M^n).mulVec initial)=0) ↔
      (∀ n < Fintype.card J, readout ((M^n).mulVec initial)=0) :=
  matrix_readout_zero_iff M (orbitReadout readout initial)

theorem finite_nonzero_witness (M : Matrix J J R) (readout : (J → R) →ₗ[R] R)
    (initial : J → R) (nonzero : ∃ n, readout ((M^n).mulVec initial)≠0) :
    ∃ n < Fintype.card J, readout ((M^n).mulVec initial)≠0 := by
  classical
  by_contra absent
  have allzero := (orbit_readout_zero_iff M readout initial).mpr
    (fun n hn => by by_contra h; exact absent ⟨n,hn,h⟩)
  obtain ⟨n,hn⟩ := nonzero
  exact hn (allzero n)

theorem linear_orbit_eq_matrix (step : (J → R) →ₗ[R] (J → R)) (initial : J → R) (n : ℕ) :
    ((LinearMap.toMatrix' step)^n).mulVec initial=((step : (J → R) → J → R)^[n]) initial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,LinearMap.toMatrix'_mulVec]
    exact (Function.iterate_succ_apply' (step : (J → R) → J → R) n initial).symm

theorem linear_finite_nonzero_witness (step : (J → R) →ₗ[R] (J → R))
    (readout : (J → R) →ₗ[R] R) (initial : J → R)
    (nonzero : ∃ n, readout (((step : (J → R) → J → R)^[n]) initial)≠0) :
    ∃ n < Fintype.card J, readout (((step : (J → R) → J → R)^[n]) initial)≠0 := by
  have hn : ∃ n, readout (((LinearMap.toMatrix' step)^n).mulVec initial)≠0 := by
    simpa only [linear_orbit_eq_matrix] using nonzero
  obtain ⟨n,hn,he⟩ := finite_nonzero_witness (LinearMap.toMatrix' step) readout initial hn
  exact ⟨n,hn,by simpa only [linear_orbit_eq_matrix] using he⟩

def pairVector (x : J → R) : J × J → R := fun ij => x ij.1*x ij.2

def pairOperator (M : Matrix J J R) : Matrix (J × J) (J × J) R :=
  fun ij kl => M ij.1 kl.1*M ij.2 kl.2

theorem pairOperator_apply (M : Matrix J J R) (x : J → R) :
    (pairOperator M).mulVec (pairVector x)=pairVector (M.mulVec x) := by
  ext ij
  simp only [pairOperator,pairVector,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem paired_orbit (M : Matrix J J R) (initial : J → R) (n : ℕ) :
    ((pairOperator M)^n).mulVec (pairVector initial)=
      pairVector ((M^n).mulVec initial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec,ih,pairOperator_apply,
      Matrix.mulVec_mulVec,← pow_succ']

/-- A quadratic moment observable cannot first become nonzero beyond the
explicit squared dimension. This says nothing about whether it MUST become
nonzero on a persistent NC source: that remains the LCP forcing problem. -/
theorem quadratic_finite_nonzero_witness (M : Matrix J J R)
    (readout : (J × J → R) →ₗ[R] R) (initial : J → R)
    (nonzero : ∃ n, readout (pairVector ((M^n).mulVec initial))≠0) :
    ∃ n < (Fintype.card J)^2, readout (pairVector ((M^n).mulVec initial))≠0 := by
  have hex : ∃ n, readout (((pairOperator M)^n).mulVec (pairVector initial))≠0 := by
    simpa only [paired_orbit] using nonzero
  obtain ⟨n,hn,he⟩ := finite_nonzero_witness (pairOperator M) readout (pairVector initial) hex
  refine ⟨n,?_,?_⟩
  · simpa only [Fintype.card_prod,pow_two] using hn
  · simpa only [paired_orbit] using he

end Foundations.Substitutions.Dynamics.FiniteMomentObservation
