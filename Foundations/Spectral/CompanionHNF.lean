import Mathlib
import Foundations.PrimeIdealLattices

/-!
# Companion HNF presentations for arbitrary signed relations

The reordered companion columns form a triangular integer presentation for
every signed relation. A zero constant term produces a retained zero column
at coordinate zero, not a failed HNF computation. Positive diagonals are a
separate requirement of finite-quotient consumers. The empty relation gives
the zero-dimensional presentation.
-/

namespace Foundations
namespace Spectral

open Foundations.FiniteAdelicCarrier.Executable

/-- Column `k` of the companion matrix `M := companion rel`, written directly
as a `ZVector`, closed-form in `rel`, `n`, `k` -- reordered so that the
*last* companion column (`|rel(0)| · e_0`) comes first (`k = 0`) and the
remaining columns follow in their original order. The diagonal uses
`|rel(0)|` (via `natAbs`) so no sign hypothesis on `rel(0)` is ever needed --
just `rel(0) ≠ 0`, negating the whole column would corrupt nothing since a
basis vector's sign never changes the ℤ-span it generates. -/
def companionHNFCol (rel : List ℤ) (n k : ℕ) : ZVector :=
  (List.range n).map (fun i =>
    if k = 0 then (if i = 0 then ((rel.getD 0 0).natAbs : ℤ) else 0)
    else (if i = 0 then rel.getD (n - k) 0 else if i = k then 1 else 0))

/-- The reordered companion-column basis, as a plain list. -/
def companionHNFBasis (rel : List ℤ) : List ZVector :=
  (List.range rel.length).map (companionHNFCol rel rel.length)

/-- The displayed HNF lattice for the ideal `(β)`, closed-form in `rel`. -/
def companionHNFLattice (rel : List ℤ) : DisplayedHNFLattice where
  rank := rel.length
  basis := companionHNFBasis rel

@[simp] theorem companionHNFCol_length (rel : List ℤ) (n k : ℕ) :
    (companionHNFCol rel n k).length = n := by
  simp [companionHNFCol]

@[simp] theorem zcoeff_companionHNFCol (rel : List ℤ) (n k i : ℕ) (hi : i < n) :
    zcoeff (companionHNFCol rel n k) i =
      if k = 0 then (if i = 0 then ((rel.getD 0 0).natAbs : ℤ) else 0)
      else (if i = 0 then rel.getD (n - k) 0 else if i = k then 1 else 0) := by
  unfold zcoeff companionHNFCol
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp

theorem companionHNFCol_diag (rel : List ℤ) (n k : ℕ) (hk : k < n) :
    zcoeff (companionHNFCol rel n k) k =
      if k = 0 then ((rel.getD 0 0).natAbs : ℤ) else 1 := by
  rw [zcoeff_companionHNFCol rel n k k hk]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · simp [hk0]
  · simp [Nat.pos_iff_ne_zero.mp hk0, ne_of_gt hk0]

theorem companionHNFLattice_diag (rel : List ℤ) (j : ℕ) (hj : j < rel.length) :
    (companionHNFLattice rel).diag j =
      if j = 0 then ((rel.getD 0 0).natAbs : ℤ) else 1 := by
  unfold DisplayedHNFLattice.diag companionHNFLattice companionHNFBasis
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simpa using companionHNFCol_diag rel rel.length j hj

/-- A zero constant coefficient leaves an explicit missing pivot. -/
theorem companionHNFLattice_zeroPivot (rel : List ℤ) (hn : 0 < rel.length)
    (hzero : rel.getD 0 0 = 0) :
    0 ∈ (companionHNFLattice rel).missingPivots := by
  rw [DisplayedHNFLattice.mem_missingPivots_iff]
  refine ⟨hn, ?_⟩
  rw [companionHNFLattice_diag rel 0 hn]
  simp only [hzero, Int.natAbs_zero, Int.natCast_zero, if_true]

/-- The free integer coordinate left by a zero constant coefficient. -/
def companionFreeCoordinate (rel : List ℤ) (hn : 0 < rel.length) :
    (Fin rel.length → ℤ) →ₗ[ℤ] ℤ :=
  ∑ i : Fin rel.length,
    (if i.val = 0 then (1 : ℤ) else -rel.getD (rel.length - i.val) 0) •
      LinearMap.proj i

theorem companionFreeCoordinate_single (rel : List ℤ) (hn : 0 < rel.length)
    (i : Fin rel.length) (z : ℤ) :
    companionFreeCoordinate rel hn (Pi.single i z) =
      (if i.val = 0 then (1 : ℤ) else -rel.getD (rel.length - i.val) 0) * z := by
  simp only [companionFreeCoordinate, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_zero]
  simp

theorem companionHNFCol_as_function (rel : List ℤ) (hn : 0 < rel.length)
    (j : Fin rel.length) :
    zfun rel.length (companionHNFCol rel rel.length j.val) =
      if j.val = 0 then
        ((rel.getD 0 0).natAbs : ℤ) • Pi.single ⟨0, hn⟩ 1
      else rel.getD (rel.length - j.val) 0 • Pi.single ⟨0, hn⟩ 1 + Pi.single j 1 := by
  ext i
  simp only [zfun, zcoeff_companionHNFCol rel rel.length j.val i.val i.isLt]
  by_cases hj : j.val = 0
  · simp [hj, Pi.single_apply, Fin.ext_iff]
  · simp [hj, Pi.single_apply, Fin.ext_iff]
    by_cases hi : i.val = 0
    · simp [hi, Ne.symm hj]
    · simp [hi]

theorem companionFreeCoordinate_column_zero (rel : List ℤ) (hn : 0 < rel.length)
    (hzero : rel.getD 0 0 = 0) (j : Fin rel.length) :
    companionFreeCoordinate rel hn
      (zfun rel.length (companionHNFCol rel rel.length j.val)) = 0 := by
  rw [companionHNFCol_as_function rel hn j]
  by_cases hj : j.val = 0
  · simp only [hj, if_true, hzero, Int.natAbs_zero, Int.natCast_zero,
      zero_smul, map_zero]
  · simp only [hj, if_false, map_add, map_smul,
      companionFreeCoordinate_single, smul_eq_mul]
    simp [hj]

/-- The deficient quotient maps onto ℤ, proving infinitude rather than merely
failure of the finite-presentation checker. -/
theorem companionHNFLattice_quotient_infinite (rel : List ℤ)
    (hn : 0 < rel.length) (hzero : rel.getD 0 0 = 0) :
    Infinite ((Fin rel.length → ℤ) ⧸ (companionHNFLattice rel).moduleSpan) := by
  let f := companionFreeCoordinate rel hn
  have hker : (companionHNFLattice rel).moduleSpan ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, hj, rfl⟩
    have hjn : j < rel.length := by
      simpa [companionHNFLattice, companionHNFBasis] using hj
    change f (zfun rel.length ((companionHNFBasis rel).getD j [])) = 0
    have hget : (companionHNFBasis rel).getD j [] =
        companionHNFCol rel rel.length j := by
      simp [companionHNFBasis, List.getD_eq_getElem?_getD,
        List.getElem?_range hjn]
    rw [hget]
    exact companionFreeCoordinate_column_zero rel hn hzero ⟨j, hjn⟩
  let q := (companionHNFLattice rel).moduleSpan.liftQ f hker
  have hsurj : Function.Surjective q := by
    intro z
    refine ⟨Submodule.Quotient.mk (Pi.single ⟨0, hn⟩ z), ?_⟩
    change companionFreeCoordinate rel hn (Pi.single ⟨0, hn⟩ z) = z
    rw [companionFreeCoordinate_single]
    simp
  exact Infinite.of_surjective q hsurj

/-- The companion presentation is valid for every relation, retaining any
missing pivot in its original coordinate slot. -/
theorem companionHNFLattice_shapeValid
    (rel : List ℤ) :
    (companionHNFLattice rel).presentationValid = true := by
  unfold DisplayedHNFLattice.presentationValid companionHNFLattice companionHNFBasis
  rw [Bool.and_eq_true]
  constructor
  · simp
  · rw [List.all_eq_true]
    intro j hj
    simp only [List.mem_range] at hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
    rw [Bool.and_eq_true, Bool.and_eq_true]
    have hcolget :
        (List.map (companionHNFCol rel rel.length) (List.range rel.length)).getD j [] =
          companionHNFCol rel rel.length j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
      simp
    refine ⟨⟨by simp [companionHNFCol], ?_⟩, ?_⟩
    · simp only [DisplayedHNFLattice.diag, hcolget]
      rw [decide_eq_true_eq, companionHNFCol_diag rel rel.length j hj]
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · rw [if_pos hj0]; omega
      · rw [if_neg (Nat.pos_iff_ne_zero.mp hj0)]; norm_num
    · rw [List.all_eq_true]
      intro i hi
      simp only [List.mem_range] at hi
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      simp only [DisplayedHNFLattice.diag, hcolget]
      rw [companionHNFCol_diag rel rel.length j hj,
        zcoeff_companionHNFCol rel rel.length j i hi]
      constructor
      · intro hz
        by_cases hj0 : j = 0
        · subst j
          have hzero : rel.getD 0 0 = 0 := by simpa using hz
          simp only [hzero, Int.natAbs_zero, Int.natCast_zero, if_true, ite_self]
        · simp [hj0] at hz
      · intro hji
        have hi0 : i ≠ 0 := by omega
        have hij : i ≠ j := by omega
        simp [hi0, hij]

/-- Exact diagonal product, including deficient and empty presentations.
A zero product records deficiency; it is not a finite quotient cardinality. -/
theorem companionHNFLattice_index
    (rel : List ℤ) :
    (companionHNFLattice rel).index =
      if 0 < rel.length then (rel.getD 0 0).natAbs else 1 := by
  unfold DisplayedHNFLattice.index DisplayedHNFLattice.diag companionHNFLattice
  have hlen : (companionHNFBasis rel).length = rel.length := by simp [companionHNFBasis]
  have hstep : ∀ m : ℕ, m ≤ rel.length →
      (List.range m).foldl
        (fun acc j => acc * (zcoeff ((companionHNFBasis rel).getD j []) j).natAbs) 1 =
        if 0 < m then (rel.getD 0 0).natAbs else 1 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega)]
        have hjlt : m < rel.length := by omega
        have hget : (companionHNFBasis rel).getD m [] = companionHNFCol rel rel.length m := by
          unfold companionHNFBasis
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjlt]
          simp
        rw [hget, companionHNFCol_diag rel rel.length m hjlt]
        rcases Nat.eq_zero_or_pos m with hm0 | hm0
        · subst hm0; simp [Int.natAbs_abs]
        · simp [hm0, Nat.pos_iff_ne_zero.mp hm0]
  exact hstep rel.length le_rfl

structure FullRankHNFArtifact (L : DisplayedHNFLattice) where
  lattice : DisplayedHNFLattice
  lattice_eq : lattice = L
  fullRank : lattice.shapeValid = true

/-- The reason is obtained from the same relation and HNF result. A mere
checker failure never manufactures an infinitude proof. -/
def companionHNFObstruction (rel : List ℤ)
    (failed : (companionHNFLattice rel).shapeValid = false) :
    FiniteQuotientObstruction (companionHNFLattice rel) :=
  if h : 0 < rel.length ∧ rel.getD 0 0 = 0 then
    .infiniteQuotient ⟨companionHNFLattice_quotient_infinite rel h.1 h.2⟩ failed
  else .finiteCheckRejected failed


/-- The constructor's ring stores the polynomial's lower coefficients.
Its companion relation is their negation, normalized to the ring rank. -/
def _root_.Foundations.FiniteAdelicCarrier.Executable.ExactPowerBasisRing.relationHNF
    (R : ExactPowerBasisRing) : DisplayedHNFLattice :=
  companionHNFLattice ((znormalize R.rank R.relation).map Neg.neg)


end Spectral
end Foundations
