import Mathlib
import Foundations.PrimeIdealLattices
import Foundations.Spectral.QPowerBasisSource
open Foundations
open Polynomial
open Foundations.FiniteAdelicCarrier.Executable
open scoped BigOperators
namespace Foundations.Spectral.RelationPowerBasis

/-! The companion relation determines the algebraic number field used by the Pisot
construction.  This file realizes that relation as `AdjoinRoot` over `ℚ`, identifies its
canonical power basis, and connects companion-coordinate arithmetic with evaluation at
the algebraic root. -/
/-! ### Relation-generated algebraic source model

The exact displayed companion relation now has a canonical algebraic model:
the corresponding rational AdjoinRoot field with its canonical power basis.
The companion/relation compatibility is retained as an explicit theorem-facing
check, while the coordinate map and its density are constructed. -/
noncomputable def adjoinRootRelationPolynomial
    (R : ExactPowerBasisRing) : ℚ[X] :=
  X ^ R.rank + ∑ i ∈ Finset.range R.rank,
    C (R.relation.getD i 0 : ℚ) * X ^ i

structure AdjoinRootPowerBasisModel
    (R : ExactPowerBasisRing) where
  irreducible : Irreducible (adjoinRootRelationPolynomial R)
  degree_eq_rank :
    (adjoinRootRelationPolynomial R).natDegree = R.rank
  rank_pos : 0 < R.rank

theorem AdjoinRootPowerBasisModel.root_relation
    {R : ExactPowerBasisRing} (M : AdjoinRootPowerBasisModel R) :
    (AdjoinRoot.root (adjoinRootRelationPolynomial R)) ^ R.rank +
        ∑ i ∈ Finset.range R.rank,
          (R.relation.getD i 0 : ℚ) *
            (AdjoinRoot.root (adjoinRootRelationPolynomial R)) ^ i = 0 := by
  let f := adjoinRootRelationPolynomial R
  have h : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  change (AdjoinRoot.mk f Polynomial.X) ^ R.rank +
      ∑ i ∈ Finset.range R.rank,
        AdjoinRoot.mk f (Polynomial.C (R.relation.getD i 0 : ℚ)) *
          (AdjoinRoot.mk f Polynomial.X) ^ i = 0
  simp_rw [← map_pow, ← map_mul]
  rw [← map_sum, ← map_add]
  change AdjoinRoot.mk f f = 0
  exact h

theorem companion_shift_sum
    {K : Type*} [CommRing K]
    (n : ℕ) (q : Fin (n + 1) → K) (z : K) :
    (∑ i : Fin (n + 1),
      (if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) *
        z ^ (i : ℕ)) =
      (∑ j : Fin n, q ⟨j.1, by omega⟩ * z ^ (j : ℕ)) * z := by
  rw [Fin.sum_univ_succ]
  simp [pow_succ]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem companion_beta_sum
    {K : Type*} [CommRing K]
    (n : ℕ) (q r : Fin (n + 1) → K) (z : K)
    (hz : z ^ (n + 1) + ∑ i : Fin (n + 1), r i * z ^ (i : ℕ) = 0) :
    (∑ i : Fin (n + 1),
      ((if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) -
        q ⟨n, by omega⟩ * r i) * z ^ (i : ℕ)) =
      (∑ i : Fin (n + 1), q i * z ^ (i : ℕ)) * z := by
  have hsplit :
      (∑ i : Fin (n + 1),
        ((if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) -
          q ⟨n, by omega⟩ * r i) * z ^ (i : ℕ)) =
        (∑ i : Fin (n + 1),
          (if h : i ≠ 0 then q ⟨(Fin.pred i h).1, by omega⟩ else 0) *
            z ^ (i : ℕ)) -
          q ⟨n, by omega⟩ *
            (∑ i : Fin (n + 1), r i * z ^ (i : ℕ)) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    apply congrArg₂ (· - ·) rfl
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsplit, companion_shift_sum n q z]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  simp [pow_succ]
  have hz' : z ^ n * z + r 0 +
      ∑ x : Fin n, r x.succ * (z ^ (x : ℕ) * z) = 0 := by
    simpa [Fin.sum_univ_succ, pow_succ, add_assoc] using hz
  have hcast : (fun j : Fin n => q ⟨j.1, by omega⟩) =
      (fun j : Fin n => q j.castSucc) := by
    funext j
    rfl
  have hlast : q ⟨n, by omega⟩ = q (Fin.last n) := by rfl
  have hsum : (∑ j : Fin n, q ⟨j.1, by omega⟩ * z ^ (j : ℕ)) =
      ∑ j : Fin n, q j.castSucc * z ^ (j : ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rfl
  rw [hsum, hlast]
  linear_combination -q (Fin.last n) * hz

noncomputable abbrev AdjoinRootPowerBasisModel.K
    {R : ExactPowerBasisRing} (_M : AdjoinRootPowerBasisModel R) : Type :=
  AdjoinRoot (adjoinRootRelationPolynomial R)

noncomputable def AdjoinRootPowerBasisModel.coordinate
    {R : ExactPowerBasisRing} (M : AdjoinRootPowerBasisModel R) :
    QCoordinateState R.rank →+ M.K := by
  letI : Fact (Irreducible (adjoinRootRelationPolynomial R)) :=
    ⟨M.irreducible⟩
  let pb := AdjoinRoot.powerBasis M.irreducible.ne_zero
  have hdim : pb.dim = R.rank := by
    simpa [pb] using M.degree_eq_rank
  let fwd : (Fin pb.dim) → Fin R.rank := fun i =>
    ⟨i.1, by simpa [hdim] using i.2⟩
  refine
    { toFun := fun q => pb.basis.equivFun.symm (fun i => q (fwd i))
      map_zero' := by simp
      map_add' := by
        intro x y
        rw [← pb.basis.equivFun.symm.map_add]
        congr 1 }

theorem AdjoinRootPowerBasisModel.coordinate_surjective
    {R : ExactPowerBasisRing} (M : AdjoinRootPowerBasisModel R) :
    Function.Surjective M.coordinate := by
  letI : Fact (Irreducible (adjoinRootRelationPolynomial R)) :=
    ⟨M.irreducible⟩
  let pb := AdjoinRoot.powerBasis M.irreducible.ne_zero
  have hdim : pb.dim = R.rank := by
    simpa [pb] using M.degree_eq_rank
  intro x
  obtain ⟨c, hc⟩ := pb.basis.equivFun.symm.surjective x
  let q : QCoordinateState R.rank := fun i =>
    c ⟨i.1, by simpa [hdim] using i.2⟩
  refine ⟨q, ?_⟩
  change pb.basis.equivFun.symm
    (fun i => q ⟨i.1, by simpa [hdim] using i.2⟩) = x
  rw [show (fun i => q ⟨i.1, by simpa [hdim] using i.2⟩) = c by
    funext i; rfl]
  exact hc

theorem AdjoinRootPowerBasisModel.coordinate_eq_power_sum
    {R : ExactPowerBasisRing} (M : AdjoinRootPowerBasisModel R)
    (q : QCoordinateState R.rank) :
    M.coordinate q =
      ∑ i : Fin (adjoinRootRelationPolynomial R).natDegree,
        (q ⟨i.1, by simpa [M.degree_eq_rank] using i.2⟩ : M.K) *
          (AdjoinRoot.root (adjoinRootRelationPolynomial R)) ^ (i : ℕ) := by
  letI : Fact (Irreducible (adjoinRootRelationPolynomial R)) :=
    ⟨M.irreducible⟩
  let pb := AdjoinRoot.powerBasis M.irreducible.ne_zero
  have hdim : pb.dim = R.rank := by
    simpa [pb] using M.degree_eq_rank
  let fwd : (Fin pb.dim) → Fin R.rank := fun i =>
    ⟨i.1, by simpa [hdim] using i.2⟩
  change pb.basis.equivFun.symm (fun i => q (fwd i)) = _
  rw [Module.Basis.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pb.basis_eq_pow]
  rw [show pb.gen = AdjoinRoot.root (adjoinRootRelationPolynomial R) by rfl]
  simp [fwd, Algebra.smul_def]

theorem AdjoinRootPowerBasisModel.coordinate_eq_power_sum_rank
    {R : ExactPowerBasisRing} (M : AdjoinRootPowerBasisModel R)
    (q : QCoordinateState R.rank) :
    M.coordinate q =
      ∑ i : Fin R.rank,
        (q i : M.K) *
          (AdjoinRoot.root (adjoinRootRelationPolynomial R)) ^ (i : ℕ) := by
  have hsum := M.coordinate_eq_power_sum q
  let e : Fin R.rank ≃ Fin (adjoinRootRelationPolynomial R).natDegree :=
    finCongr M.degree_eq_rank.symm
  let g : Fin (adjoinRootRelationPolynomial R).natDegree → M.K :=
    fun i => (q ⟨i.1, by simpa [M.degree_eq_rank] using i.2⟩ : M.K) *
      (AdjoinRoot.root (adjoinRootRelationPolynomial R)) ^ (i : ℕ)
  have heq : (∑ i : Fin R.rank, g (e i)) = ∑ i, g i :=
    Equiv.sum_comp e g
  rw [hsum, ← heq]
  apply Finset.sum_congr rfl
  intro i hi
  rfl

noncomputable def AdjoinRootPowerBasisModel.toQPowerBasisSourcePresentation
    {R : ExactPowerBasisRing}
    [Fact (Irreducible (adjoinRootRelationPolynomial R))]
    (M : AdjoinRootPowerBasisModel R)
    [TopologicalSpace M.K]
    (hbeta : ∀ q : QCoordinateState R.rank,
      M.coordinate (rationalBetaMul R q) =
        M.coordinate q * AdjoinRoot.root (adjoinRootRelationPolynomial R)) :
    QPowerBasisSourcePresentation (K := M.K) R := by
  refine
    { coordinate := M.coordinate
      coordinate_dense := by
        apply Function.Surjective.denseRange
        exact M.coordinate_surjective
      beta := AdjoinRoot.root (adjoinRootRelationPolynomial R)
      beta_intertwines := ?_ }
  exact hbeta

end Foundations.Spectral.RelationPowerBasis
