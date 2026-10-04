import Mathlib
import Foundations.Substitutions.Geometry.ExactGamma
import Foundations.Substitutions.Dynamics.RecurrenceLattice

/-!
# Closure of the translation carrier Γ under the box-descent step

Generic in the substitution: the carrier `betaLocalizedReturnCarrier` is closed
under subtraction at a common localization depth, so `βx − digit` stays in the
carrier whenever `x` does and the digit is a return-lattice vector. When the
return lattice is everything (as it is for the Parry substitution of a greedy
orbit), every prefix digit qualifies.
-/

namespace Foundations.Substitutions.Geometry.ExactGamma

open Foundations.WordSubstitution
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics

/-! ### `betaLocalizedReturnCarrier` is closed under subtraction

Not previously established: the carrier's own definition is an existential
over the localization depth `n`, so subtracting two points at *different*
depths needs first raising both to a common depth. -/

theorem betaLocalizedReturnCarrier_raise
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (T : AlphabetTable A)
    (weight : A → ZVector) (hweight : ExactWeightTransportValid R σ weight)
    {q : QCoordinateState R.rank} {n : ℕ} {v : StrandLattice A}
    (hv : v ∈ SubstitutionRecurrence.returnLattice σ)
    (hqv : rationalBetaPowMul R n q =
      rationalizeZVector R.rank (latticePowerBasisVector R.rank T weight v)) :
    rationalBetaPowMul R (n+1) q =
      rationalizeZVector R.rank
        (latticePowerBasisVector R.rank T weight ((incidenceMatrixInt σ).mulVec v)) := by
  rw [rationalBetaPowMul_succ, hqv, rationalBetaMul_rationalizeZVector,
    latticePowerBasisVector_incidence_of_weightTransport R T σ weight hweight]

theorem betaLocalizedReturnCarrier_raise_mem
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (T : AlphabetTable A)
    (weight : A → ZVector) (hweight : ExactWeightTransportValid R σ weight)
    (hne : NonErasing σ)
    {q : QCoordinateState R.rank} {n : ℕ} {v : StrandLattice A}
    (hv : v ∈ SubstitutionRecurrence.returnLattice σ)
    (hqv : rationalBetaPowMul R n q =
      rationalizeZVector R.rank (latticePowerBasisVector R.rank T weight v)) :
    ∀ k : ℕ, ∃ w : StrandLattice A, w ∈ SubstitutionRecurrence.returnLattice σ ∧
      rationalBetaPowMul R (n+k) q =
        rationalizeZVector R.rank (latticePowerBasisVector R.rank T weight w) := by
  intro k
  induction k with
  | zero => exact ⟨v, hv, by simpa using hqv⟩
  | succ k ih =>
    obtain ⟨w, hw, hqw⟩ := ih
    refine ⟨(incidenceMatrixInt σ).mulVec w,
      SubstitutionRecurrence.incidence_mem_returnLattice hne hw, ?_⟩
    rw [show n + (k+1) = (n+k)+1 from by omega]
    exact betaLocalizedReturnCarrier_raise R σ T weight hweight hw hqw

theorem rationalizeZVector_zsub (n : ℕ) (x y : ZVector) :
    rationalizeZVector n (zsub n x y) =
      rationalizeZVector n x - rationalizeZVector n y := by
  funext i
  simp only [rationalizeZVector_apply, Pi.sub_apply]
  show ((zcoeff (zsub n x y) i.1 : ℤ) : ℚ) = _
  have : zcoeff (zsub n x y) i.1 = zcoeff x i.1 - zcoeff y i.1 := by
    unfold zsub zcoeff
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt]
    rfl
  rw [this]
  push_cast
  rfl

theorem rationalBetaPowMul_sub (R : ExactPowerBasisRing) (n : ℕ)
    (x y : QCoordinateState R.rank) :
    rationalBetaPowMul R n (x - y) =
      rationalBetaPowMul R n x - rationalBetaPowMul R n y := by
  induction n with
  | zero => simp [rationalBetaPowMul]
  | succ n ih => rw [rationalBetaPowMul_succ, rationalBetaPowMul_succ,
      rationalBetaPowMul_succ, ih, rationalBetaMul_sub]

theorem betaLocalizedReturnCarrier_sub_mem
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (T : AlphabetTable A)
    (weight : A → ZVector) (hweight : ExactWeightTransportValid R σ weight)
    (hne : NonErasing σ)
    {q1 q2 : QCoordinateState R.rank}
    (hq1 : q1 ∈ betaLocalizedReturnCarrier R σ T weight)
    (hq2 : q2 ∈ betaLocalizedReturnCarrier R σ T weight) :
    q1 - q2 ∈ betaLocalizedReturnCarrier R σ T weight := by
  obtain ⟨n1, v1, hv1, hqv1⟩ := hq1
  obtain ⟨n2, v2, hv2, hqv2⟩ := hq2
  obtain ⟨w1, hw1, hqw1⟩ :=
    betaLocalizedReturnCarrier_raise_mem R σ T weight hweight hne hv1 hqv1 (n2)
  obtain ⟨w2, hw2, hqw2⟩ :=
    betaLocalizedReturnCarrier_raise_mem R σ T weight hweight hne hv2 hqv2 (n1)
  refine ⟨n2 + n1, w1 - w2, (SubstitutionRecurrence.returnLattice σ).sub_mem hw1 hw2, ?_⟩
  have heq1 : rationalBetaPowMul R (n1 + n2) q1 =
      rationalizeZVector R.rank (latticePowerBasisVector R.rank T weight w1) := hqw1
  rw [show n1 + n2 = n2 + n1 from by omega] at heq1
  rw [rationalBetaPowMul_sub, heq1, hqw2, latticePowerBasisVector_sub, rationalizeZVector_zsub]


/-- **The box-descent child stays in the carrier when the return lattice is
everything.** -/
theorem child_mem_betaLocalizedReturnCarrier_of_top
    {A : Type*} [Fintype A] [DecidableEq A]
    (R : ExactPowerBasisRing) (σ : Substitution A) (T : AlphabetTable A)
    (weight : A → ZVector) (hweight : ExactWeightTransportValid R σ weight)
    (hne : NonErasing σ)
    (htop : SubstitutionRecurrence.returnLattice σ = ⊤)
    {x : QCoordinateState R.rank}
    (hx : x ∈ betaLocalizedReturnCarrier R σ T weight)
    (b : A) (j : ℕ) :
    rationalBetaMul R x -
        rationalizeZVector R.rank (wordPowerBasisVector R.rank weight ((σ b).take j)) ∈
      betaLocalizedReturnCarrier R σ T weight := by
  apply betaLocalizedReturnCarrier_sub_mem R σ T weight hweight hne
  · exact rationalBetaMul_mem_betaLocalizedReturnCarrier R σ T weight hne hweight hx
  · rw [← latticePowerBasisVector_wordVector]
    apply rationalizedReturn_mem_betaLocalizedReturnCarrier
    rw [htop]; trivial

end Foundations.Substitutions.Geometry.ExactGamma
