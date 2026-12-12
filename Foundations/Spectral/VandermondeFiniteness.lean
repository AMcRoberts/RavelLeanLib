import Mathlib

/-!
# Bounded evaluation at distinct algebraic conjugates forces finiteness

This is the mechanism that closes Γ's finiteness in the
`Boundary.gammaDescent` construction, replacing the earlier "non-unit is open"
framing: it is not a unit/non-unit dichotomy at all. If `f : Fin n → ℂ` is
injective (e.g. `n` *distinct* Galois conjugates of a Perron root, guaranteed
whenever the companion polynomial is irreducible, since irreducible
polynomials in characteristic zero are separable), then evaluating an
integer vector `v : Fin n → ℤ` at every one of the `f j` simultaneously is an
*injective* linear operation (`Matrix.vandermonde f` is invertible, by the
classical Vandermonde determinant formula already in Mathlib). Consequently,
if all `n` evaluations stay in a bounded region -- which is exactly what the
constructor already supplies: the expanding coordinate bounded by
`omega_dual` (the box), and the stable coordinates bounded by
`qImage_bounded` in `Boundary.mtData` -- there are only finitely many such
`v`. No p-adic/finite-place data is needed for this case at all; that
machinery is for the complementary (reducible companion polynomial) case,
where the Archimedean conjugates alone do not span every coordinate.
-/

namespace Foundations
namespace Spectral

open Matrix

/-- The exact inverse-image bound: each coefficient of `v` is controlled by a
fixed linear combination (via the Vandermonde inverse) of the bounds on the
evaluations. This is the finite, purely linear-algebraic content -- no
topology, no continuity argument, just Cramer's rule via `Matrix.nonsing_inv`. -/
theorem norm_coeff_le_of_forall_eval_le
    {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f)
    (v : Fin n → ℤ) (M : Fin n → ℝ)
    (hv : ∀ j, ‖∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)‖ ≤ M j)
    (i : Fin n) :
    ‖(v i : ℂ)‖ ≤ ∑ j : Fin n, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j := by
  set A : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde f with hA_def
  have hdetne : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hf
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetne
  have hAv : A.mulVec (fun k => (v k : ℂ)) = fun j => ∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ) := by
    funext j
    simp only [A, Matrix.mulVec, Matrix.vandermonde_apply, dotProduct]
    congr 1
    funext k
    ring
  have hveq : (fun k => (v k : ℂ)) = A⁻¹.mulVec (fun j => ∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)) := by
    rw [← hAv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  have hveq_i : (v i : ℂ) =
      ∑ j : Fin n, A⁻¹ i j * (∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)) := by
    have hcongr := congrFun hveq i
    simpa [Matrix.mulVec, dotProduct] using hcongr
  rw [hveq_i]
  calc ‖∑ j : Fin n, A⁻¹ i j * (∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ))‖
      ≤ ∑ j : Fin n, ‖A⁻¹ i j * (∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ))‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin n, ‖A⁻¹ i j‖ * ‖∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)‖ := by
        simp [norm_mul]
    _ ≤ ∑ j : Fin n, ‖A⁻¹ i j‖ * M j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)

/-- **The finiteness mechanism itself.** Bounded simultaneous evaluation at
`n` distinct points forces finitely many integer vectors. This is the
general fact that should replace "Property (F) is only known for unit
dominant-contracting numbers" -- it needs distinctness of the conjugates (automatic when the
companion polynomial is irreducible) and boundedness at every one of them
(already required data in `Boundary`), nothing else. -/
theorem finite_of_injective_eval_bounded
    {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f) (M : Fin n → ℝ) :
    {v : Fin n → ℤ |
      ∀ j, ‖∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)‖ ≤ M j}.Finite := by
  set C : Fin n → ℝ :=
    fun i => ∑ j : Fin n, ‖(Matrix.vandermonde f)⁻¹ i j‖ * M j with hC_def
  have hsubset :
      {v : Fin n → ℤ | ∀ j, ‖∑ k : Fin n, (v k : ℂ) * f j ^ (k : ℕ)‖ ≤ M j} ⊆
        {v : Fin n → ℤ | ∀ i, |v i| ≤ ⌈C i⌉} := by
    intro v hv i
    have hb := norm_coeff_le_of_forall_eval_le f hf v M hv i
    have hcast : ‖(v i : ℂ)‖ = |(v i : ℝ)| := by
      rw [Complex.norm_intCast]
    rw [hcast] at hb
    have hb' : |(v i : ℝ)| ≤ C i := hb
    have hfin : (|v i| : ℝ) ≤ (⌈C i⌉ : ℝ) := by
      calc (|v i| : ℝ) = |(v i : ℝ)| := by push_cast; ring
        _ ≤ C i := hb'
        _ ≤ (⌈C i⌉ : ℝ) := Int.le_ceil _
    exact_mod_cast hfin
  apply Set.Finite.subset _ hsubset
  have heq : {v : Fin n → ℤ | ∀ i, |v i| ≤ ⌈C i⌉} =
      Set.pi Set.univ (fun i => Set.Icc (-⌈C i⌉) ⌈C i⌉) := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc,
      abs_le]
  rw [heq]
  exact Set.Finite.pi (fun i => Set.finite_Icc _ _)

/-! ### Squarefree, not irreducible -- and *definitely* not unit

`finite_of_injective_eval_bounded` only needs `n` *distinct* complex numbers.
The right hypothesis for that is `p.Separable` (squarefree), which is
strictly weaker than `Irreducible p`: it also covers *reducible* `p` with
distinct roots across distinct factors. Concretely, every one of the
"degenerate" relations this session's certified sweep found --
`rel=[2,1] → (X-2)(X+1)`, `[3,2] → (X-3)(X+1)`, `[4,3] → (X-4)(X+1)`,
`[6,1] → (X-3)(X+2)` -- is reducible *and squarefree*: two distinct roots
each, so this same theorem applies to them unchanged, with no finite-place
data of any kind. Irreducibility was never the load-bearing hypothesis; the
`Irreducible` corollary below is a special case of this, kept only because
`PerfectField.separable_of_irreducible` is a convenient way to produce
`Separable` for that special case. The *only* case this does not reach is a
companion polynomial with a genuinely repeated root (discriminant zero) --
strictly rarer than "reducible", and the actual (much smaller) residual
question, not "reducible" or "non-unit" in general. -/

open Polynomial in
theorem exists_injective_root_enum_of_separable
    {n : ℕ} (p : Polynomial ℚ) (hp : p.Monic) (hdeg : p.natDegree = n)
    (hsep : p.Separable) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧
      ∀ i, (p.map (algebraMap ℚ ℂ)).IsRoot (f i) := by
  have hsepmap : (p.map (algebraMap ℚ ℂ)).Separable := hsep.map
  have hnodup : (p.map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsepmap
  have hne : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    have : p ≠ 0 := hp.ne_zero
    simpa [Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective] using this
  have hsplits : (p.map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits _
  have hcard : (p.map (algebraMap ℚ ℂ)).roots.card = (p.map (algebraMap ℚ ℂ)).natDegree :=
    (Polynomial.splits_iff_card_roots).mp hsplits
  have hdegmap : (p.map (algebraMap ℚ ℂ)).natDegree = n := by
    rw [Polynomial.natDegree_map]; exact hdeg
  have hcardn : (p.map (algebraMap ℚ ℂ)).roots.card = n := by rw [hcard, hdegmap]
  have hfinsetcard : (p.map (algebraMap ℚ ℂ)).roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcardn]
  have hequiv : Fin n ≃ {x // x ∈ (p.map (algebraMap ℚ ℂ)).roots.toFinset} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe]; exact hfinsetcard)).symm
  refine ⟨fun i => (hequiv i : ℂ), ?_, ?_⟩
  · intro i j hij
    exact hequiv.injective (Subtype.ext hij)
  · intro i
    have hmem : (hequiv i : ℂ) ∈ (p.map (algebraMap ℚ ℂ)).roots.toFinset := (hequiv i).2
    rw [Multiset.mem_toFinset] at hmem
    exact (Polynomial.mem_roots hne).mp hmem

open Polynomial in
/-- A refinement of `exists_injective_root_enum_of_separable` that places one
*known* root (e.g. the real Perron root `β`) at a chosen index, with the
remaining `n - 1` roots filling out the rest -- exactly the shape needed to
apply the box bound at index `0` and the shrinking-root bound everywhere
else. -/
theorem exists_injective_root_enum_of_separable_with_first
    {n : ℕ} (hn0 : 0 < n) (p : Polynomial ℚ) (hp : p.Monic) (hdeg : p.natDegree = n)
    (hsep : p.Separable) (β : ℂ) (hβroot : (p.map (algebraMap ℚ ℂ)).IsRoot β) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧ f ⟨0, hn0⟩ = β ∧
      ∀ i, (p.map (algebraMap ℚ ℂ)).IsRoot (f i) := by
  obtain ⟨f, hf, hroot⟩ := exists_injective_root_enum_of_separable p hp hdeg hsep
  have hne : p.map (algebraMap ℚ ℂ) ≠ 0 := by
    have hne' : p ≠ 0 := hp.ne_zero
    simpa [Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective] using hne'
  set roots := (p.map (algebraMap ℚ ℂ)).roots.toFinset with hrootsdef
  have hrootscard : roots.card = n := by
    have hsepmap : (p.map (algebraMap ℚ ℂ)).Separable := hsep.map
    have hnodup : (p.map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsepmap
    have hcard : (p.map (algebraMap ℚ ℂ)).roots.card = (p.map (algebraMap ℚ ℂ)).natDegree :=
      (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits _)
    have hdegmap : (p.map (algebraMap ℚ ℂ)).natDegree = n := by
      rw [Polynomial.natDegree_map]; exact hdeg
    rw [hrootsdef, Multiset.toFinset_card_of_nodup hnodup, hcard, hdegmap]
  have himg_sub : Finset.image f Finset.univ ⊆ roots := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨i, rfl⟩ := hy
    rw [hrootsdef, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hne).mpr (hroot i)
  have himg_card : (Finset.image f Finset.univ).card = n := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have himg_eq : Finset.image f Finset.univ = roots :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [himg_card, hrootscard])
  have hβmem : β ∈ Finset.image f Finset.univ := by
    rw [himg_eq, hrootsdef, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hne).mpr hβroot
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hβmem
  obtain ⟨i0, hi0⟩ := hβmem
  refine ⟨f ∘ Equiv.swap i0 ⟨0, hn0⟩, hf.comp (Equiv.swap i0 ⟨0, hn0⟩).injective, ?_, ?_⟩
  · simp [Function.comp, Equiv.swap_apply_right, hi0]
  · intro i
    exact hroot _

/-- Irreducible is a special case: it forces `Separable` in characteristic
zero, with no positive-characteristic subtlety, so it lands in the general
theorem above. -/
theorem exists_injective_root_enum
    {n : ℕ} (p : Polynomial ℚ) (hp : p.Monic) (hdeg : p.natDegree = n)
    (hirr : Irreducible p) :
    ∃ f : Fin n → ℂ, Function.Injective f ∧
      ∀ i, (p.map (algebraMap ℚ ℂ)).IsRoot (f i) :=
  exists_injective_root_enum_of_separable p hp hdeg
    (PerfectField.separable_of_irreducible hirr)

/-! ### The other half of the mechanism: bounding evaluation at a shrinking root

`finite_of_injective_eval_bounded` needs a bound `M j` at *every* root, but
the constructor's own box condition (`exactGammaStates`) only bounds the
evaluation at `β` itself. The bound at every *other* root `γ` (with
`‖γ‖ < 1`, exactly the dominant-contracting admissibility law) does not need the
Vandermonde machinery at all: it is the plain fact that a bounded-digit
Horner sum evaluated at a strictly-contracting point stays bounded by a
geometric series, no matter how long the sum runs. This is the fact that
actually supplies the "stable coordinate is bounded" side of `Boundary`'s
`mtData.qImage_bounded`, once `γ` ranges over the non-`β` companion roots. -/

/-- **A bounded-digit Horner sum at a shrinking point is uniformly bounded.**
If every coefficient `v k` has `‖v k‖ ≤ D` and `‖γ‖ < 1`, then
`Σ_{k<m} v k * γ^k` is bounded by `D / (1 - ‖γ‖)` for *every* length `m`, not
merely in the limit. This is the elementary geometric-series estimate behind
every dominant-contracting "stable coordinate is bounded" argument; it needs nothing about
the vector `v` beyond a uniform bound on its entries. -/
theorem norm_horner_le_of_forall_le_of_norm_lt_one
    (γ : ℂ) (hγ : ‖γ‖ < 1) (D : ℝ) (hD : 0 ≤ D) (v : ℕ → ℂ)
    (hv : ∀ k, ‖v k‖ ≤ D) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, v k * γ ^ k‖ ≤ D / (1 - ‖γ‖) := by
  have hone : (0:ℝ) < 1 - ‖γ‖ := by linarith
  have hstep : ‖∑ k ∈ Finset.range m, v k * γ ^ k‖ ≤
      ∑ k ∈ Finset.range m, D * ‖γ‖ ^ k := by
    calc ‖∑ k ∈ Finset.range m, v k * γ ^ k‖
        ≤ ∑ k ∈ Finset.range m, ‖v k * γ ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range m, ‖v k‖ * ‖γ‖ ^ k := by
          simp [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range m, D * ‖γ‖ ^ k := by
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_right (hv k) (by positivity)
  refine hstep.trans ?_
  rw [← Finset.mul_sum]
  have hne1 : ‖γ‖ ≠ 1 := ne_of_lt hγ
  rw [geom_sum_eq hne1 m]
  have hpow0 : (0:ℝ) ≤ ‖γ‖ ^ m := by positivity
  have heq : (‖γ‖ ^ m - 1) / (‖γ‖ - 1) = (1 - ‖γ‖ ^ m) / (1 - ‖γ‖) := by
    rw [show (‖γ‖ - 1 : ℝ) = -(1 - ‖γ‖) by ring, show (‖γ‖ ^ m - 1 : ℝ) = -(1 - ‖γ‖ ^ m) by ring,
      neg_div_neg_eq]
  rw [heq]
  have hgeom : (1 - ‖γ‖ ^ m) / (1 - ‖γ‖) ≤ 1 / (1 - ‖γ‖) := by
    apply div_le_div_of_nonneg_right _ hone.le
    linarith
  calc D * ((1 - ‖γ‖ ^ m) / (1 - ‖γ‖)) ≤ D * (1 / (1 - ‖γ‖)) :=
        mul_le_mul_of_nonneg_left hgeom hD
    _ = D / (1 - ‖γ‖) := by ring

/-! ### The beta-scaling identity, at *any* companion root, not just `β`

`qEval_rationalBetaMul` (`Foundations.AdelicPowerBasis`) already proves this
identity at a real root `lam`, but its proof is pure `Finset.sum`/`ring`
algebra with no use of `ℝ` beyond being a field -- the same computation goes
through verbatim over `ℂ`, at *any* root of the relation, real or not. This
is what lets the depth-`n` substitution recursion (which literally is
repeated shift-and-subtract) be tracked at a non-`β` root `γ` exactly the way
it already is at `β`: iterating multiplies the evaluation by `γ` each time. -/

abbrev CCoordinateState (n : ℕ) := Fin n → ℂ

/-- Total coefficient extraction, the `ℂ` analogue of `qcoeff`. -/
def ccoeff {n : ℕ} (x : CCoordinateState n) (i : ℕ) : ℂ :=
  if h : i < n then x ⟨i, h⟩ else 0

@[simp] theorem ccoeff_inRange {n : ℕ} (x : CCoordinateState n) (i : Fin n) :
    ccoeff x i = x i := by simp [ccoeff, i.isLt]

/-- Complex Horner evaluation, the exact analogue of `qEval` over `ℂ`. -/
noncomputable def qEvalC {rank : ℕ} (x : CCoordinateState rank) (gam : ℂ) : ℂ :=
  ∑ i : Fin rank, ccoeff x i * gam ^ (i : ℕ)

/-- The shift-and-subtract recursion, the `ℂ` analogue of `rationalBetaMul`:
drop the top coordinate, shift the rest up, subtract the dropped coordinate
times the relation at the bottom. -/
def cBetaMul {rank : ℕ} (relation : Fin rank → ℤ) (x : CCoordinateState rank) :
    CCoordinateState rank :=
  fun i => (if i.1 = 0 then (0:ℂ) else ccoeff x (i.1 - 1)) -
    ccoeff x (rank - 1) * (relation i : ℂ)

theorem sum_shift_eq_C (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ) (gam : ℂ) :
    (∑ i : Fin n, (if i.1 = 0 then (0:ℂ) else f (i.1 - 1)) * gam ^ (i : ℕ)) =
      gam * ∑ k ∈ Finset.range (n - 1), f k * gam ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = 0 then (0:ℂ) else f (k - 1)) * gam ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_one, Nat.add_eq_zero, one_ne_zero, and_false, if_false,
    if_true, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sum_range_pred_eq_C (n : ℕ) (hn : 0 < n) (f : ℕ → ℂ) (gam : ℂ) :
    (∑ k ∈ Finset.range (n - 1), f k * gam ^ k) =
      (∑ i : Fin n, f i.1 * gam ^ (i : ℕ)) - f (n - 1) * gam ^ (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * gam ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ]
  simp only [Nat.succ_sub_one]
  ring

/-- **The core algebraic identity, at any root, real or not.** This is
`qEval_rationalBetaMul` verbatim over `ℂ`, at any `gam` satisfying the
relation's defining equation -- so the depth-`n` substitution recursion
scales evaluation at `gam` by `gam^n`, exactly as it scales evaluation at
`β` by `β^n`, whatever `gam` is. -/
theorem qEvalC_cBetaMul {rank : ℕ} (hn : 0 < rank) (relation : Fin rank → ℤ) (gam : ℂ)
    (hroot : gam ^ rank = -∑ i : Fin rank, (relation i : ℂ) * gam ^ (i : ℕ))
    (x : CCoordinateState rank) :
    qEvalC (cBetaMul relation x) gam = gam * qEvalC x gam := by
  show ∑ i : Fin rank, ccoeff (cBetaMul relation x) i * gam ^ (i : ℕ) =
      gam * ∑ i : Fin rank, ccoeff x i * gam ^ (i : ℕ)
  have hkey : (∑ i : Fin rank, ccoeff (cBetaMul relation x) i * gam ^ (i : ℕ)) =
      (∑ i : Fin rank,
        (if i.1 = 0 then (0:ℂ) else ccoeff x (i.1 - 1)) * gam ^ (i : ℕ)) -
        ccoeff x (rank - 1) *
          ∑ i : Fin rank, (relation i : ℂ) * gam ^ (i : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [ccoeff_inRange]
    unfold cBetaMul
    by_cases hi0 : i.1 = 0 <;> simp only [hi0, if_true, if_false] <;> ring
  have hroot' : (∑ i : Fin rank, (relation i : ℂ) * gam ^ (i : ℕ)) = -gam ^ rank := by
    rw [hroot]; ring
  rw [hkey, hroot', mul_neg, sub_neg_eq_add]
  have hshift := sum_shift_eq_C rank hn (fun k => ccoeff x k) gam
  rw [hshift]
  have hlast := sum_range_pred_eq_C rank hn (fun k => ccoeff x k) gam
  rw [hlast]
  show _ = gam * ∑ i : Fin rank, ccoeff x i * gam ^ (i : ℕ)
  have hpow : gam * gam ^ (rank - 1) = gam ^ rank := by
    rw [← pow_succ']
    congr 1
    omega
  rw [← hpow]
  ring

end Spectral
end Foundations
