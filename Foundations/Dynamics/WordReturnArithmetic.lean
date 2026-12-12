import Mathlib
import Foundations.LinearAlgebra.RectangularIntertwining
import Foundations.Dynamics.RecurrenceWordArithmetic
import Foundations.WordSubstitution.FiniteSubstitution
import Foundations.NumberTheory.AdelicGarsia

/-!
# Generic address, occurrence, return, and finite arithmetic

The track lemmas extracted from the former support monolith are organized here
by their mathematical dependencies rather than by source-paper provenance.
-/

namespace Foundations

/-! ## Weighted special-cylinder aggregation

These lemmas encode the multiplicity bookkeeping in the source argument equations
(16)--(19).  They deliberately separate the algebraic aggregation from the
place-specific estimates: real secondary places have multiplicity one and
complex places multiplicity two, so only the sum of multiplicities enters the
common Garsia prefactor. -/

/-- Multiplicity-weighted product of a common factor times local brackets
splits into the common factor raised to the total multiplicity and the product
of the local brackets with the same multiplicities. -/
theorem prod_common_mul_pow_eq_pow_sum_mul_prod_pow
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (b : ι → ℝ) (mult : ι → ℕ) :
    (∏ i, (q * b i) ^ mult i) =
      q ^ (∑ i, mult i) * ∏ i, (b i) ^ mult i := by
  have hfin : ∀ s : Finset ι,
      (∏ i ∈ s, (q * b i) ^ mult i) =
        q ^ (∑ i ∈ s, mult i) * ∏ i ∈ s, (b i) ^ mult i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
        rw [mul_pow, pow_add, ih]
        ring
  simpa using hfin Finset.univ

/-- If the total secondary multiplicity is `m`, the common factor contributes
exactly `q^m`. -/
theorem prod_common_mul_pow_eq_of_sum_mult
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (b : ι → ℝ) (mult : ι → ℕ) {m : ℕ}
    (hm : ∑ i, mult i = m) :
    (∏ i, (q * b i) ^ mult i) =
      q ^ m * ∏ i, (b i) ^ mult i := by
  rw [prod_common_mul_pow_eq_pow_sum_mul_prod_pow, hm]

/-- Natural powers of a real number in `[0,1]` remain at most one. -/
theorem pow_le_one_real
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ n : ℕ, x ^ n ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        x ^ n * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx0
        _ = x := one_mul x
        _ ≤ 1 := hx1

/-- A positive natural power of a nonnegative strict contraction is itself a
strict contraction. -/
theorem pow_lt_one_real_of_pos
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {n : ℕ} (hn : 0 < n) :
    x ^ n < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ]
  have hk0 : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hk1 : x ^ k ≤ 1 := pow_le_one_real hx0 (le_of_lt hx1) k
  calc
    x ^ k * x ≤ 1 * x := mul_le_mul_of_nonneg_right hk1 hx0
    _ = x := by ring
    _ < 1 := hx1

/-- A multiplicity-weighted product of nonnegative factors bounded by one is
at most one.  Complex places are handled simply by using multiplicity `2`. -/
theorem prod_pow_le_one_of_nonneg_of_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (mult : ι → ℕ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) :
    ∏ i, (b i) ^ mult i ≤ 1 := by
  apply prod_le_one_of_nonneg_of_le_one
  · intro i
    exact pow_nonneg (hb0 i) _
  · intro i
    exact pow_le_one_real (hb0 i) (hb1 i) _

/-- If at least one positive-multiplicity bracket is strictly below one, the
entire multiplicity-weighted product is strictly below one. -/
theorem prod_pow_lt_one_of_one_strict
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (mult : ι → ℕ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (i₀ : ι) (hm0 : 0 < mult i₀) (hstrict : b i₀ < 1) :
    ∏ i, (b i) ^ mult i < 1 := by
  let f : ι → ℝ := fun i => (b i) ^ mult i
  have hf0 : ∀ i, 0 ≤ f i := fun i => pow_nonneg (hb0 i) _
  have hf1 : ∀ i, f i ≤ 1 := by
    intro i
    exact pow_le_one_real (hb0 i) (hb1 i) _
  have hi0 : f i₀ < 1 := by
    dsimp [f]
    exact pow_lt_one_real_of_pos (hb0 i₀) hstrict hm0
  let rest : ℝ := ∏ i ∈ Finset.univ.erase i₀, f i
  have hrest1 : rest ≤ 1 := by
    dsimp [rest]
    have hfin : ∀ s : Finset ι, ∏ i ∈ s, f i ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hs0 : 0 ≤ ∏ i ∈ s, f i :=
            Finset.prod_nonneg (fun i hi => hf0 i)
          have hmul : f a * (∏ i ∈ s, f i) ≤ 1 * 1 :=
            mul_le_mul (hf1 a) ih hs0 (by norm_num)
          simpa using hmul
    exact hfin (Finset.univ.erase i₀)
  have hsplit : f i₀ * rest = ∏ i, f i := by
    dsimp [rest]
    exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
  have hle : f i₀ * rest ≤ f i₀ := by
    have hnonneg : 0 ≤ f i₀ * (1 - rest) :=
      mul_nonneg (hf0 i₀) (sub_nonneg.mpr hrest1)
    nlinarith
  rw [← hsplit]
  exact lt_of_le_of_lt hle hi0

/-- Abstract weighted form of the Archimedean aggregation in equations
(16) and (18): the common factor occurs exactly once after the weighted
multiplicities sum to `m` and `q^m = G`. -/
theorem weighted_archimedean_aggregation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q G : ℝ) (bracket : ι → ℝ) (mult : ι → ℕ) {m : ℕ}
    (hm : ∑ i, mult i = m) (hq : q ^ m = G) :
    (∏ i, (q * bracket i) ^ mult i) =
      G * ∏ i, (bracket i) ^ mult i := by
  rw [prod_common_mul_pow_eq_of_sum_mult q bracket mult hm, hq]

/-- Once the weighted Archimedean brackets contract and the finite-place
product is at most one, the complete normalized tail factor is strictly below
one. -/
theorem weighted_specialCylinder_product_lt_one
    {ιA ιF : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιF] [DecidableEq ιF]
    (arch : ιA → ℝ) (mult : ιA → ℕ) (fin : ιF → ℝ)
    (harch0 : ∀ i, 0 ≤ arch i) (harch1 : ∀ i, arch i ≤ 1)
    (i₀ : ιA) (hm0 : 0 < mult i₀) (hstrict : arch i₀ < 1)
    (hfin0 : ∀ i, 0 ≤ fin i) (hfin1 : ∀ i, fin i ≤ 1) :
    (∏ i, (arch i) ^ mult i) * (∏ j, fin j) < 1 := by
  have hA : (∏ i, (arch i) ^ mult i) < 1 :=
    prod_pow_lt_one_of_one_strict arch mult harch0 harch1 i₀ hm0 hstrict
  have hA0 : 0 ≤ ∏ i, (arch i) ^ mult i :=
    Finset.prod_nonneg (fun i hi => pow_nonneg (harch0 i) _)
  have hF : (∏ j, fin j) ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one fin hfin0 hfin1
  have hF0 : 0 ≤ ∏ j, fin j :=
    Finset.prod_nonneg (fun j hj => hfin0 j)
  exact mul_lt_one_of_arch_lt_one_finite_le_one hA0 hA hF0 hF


/-! ## 18A. Batched track A: weighted Garsia/tail algebra -/

namespace TrackA_GarsiaTail

/-- The standard conjugate majorant `M / (1-r)` used in the Garsia bound. -/
noncomputable def garsiaConjugateMajorant (M r : ℝ) : ℝ := M * (1 - r)⁻¹

/-- The Garsia majorant is nonnegative under the usual coefficient and
contraction hypotheses. -/
theorem garsiaConjugateMajorant_nonneg
    {M r : ℝ} (hM : 0 ≤ M) (hr : r < 1) :
    0 ≤ garsiaConjugateMajorant M r := by
  have hden : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hr))
  exact mul_nonneg hM hden

/-- It is strictly positive when the coefficient bound is positive. -/
theorem garsiaConjugateMajorant_pos
    {M r : ℝ} (hM : 0 < M) (hr : r < 1) :
    0 < garsiaConjugateMajorant M r := by
  have hden : 0 < (1 - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
  exact mul_pos hM hden

/-- Natural inverse powers can be moved through a reciprocal. -/
theorem inv_pow_eq_pow_inv_real (x : ℝ) (n : ℕ) :
    (x ^ n)⁻¹ = (x⁻¹) ^ n := by
  simp

/-- If `G` is the separation constant and `T` is the complete normalized tail
factor, then a strict tail contraction contradicts simultaneous lower and
upper estimates. -/
theorem garsiaTailContradiction
    {G x T : ℝ}
    (hG : 0 < G) (hlower : G ≤ x) (hupper : x ≤ G * T) (hT : T < 1) : False := by
  exact separation_tail_contradiction hG hlower hupper hT

/-- Weighted Archimedean aggregation followed by a finite-place contraction
can be fed directly into the abstract Garsia contradiction. -/
theorem weightedAggregationContradiction
    {ιA ιF : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιF] [DecidableEq ιF]
    (G x : ℝ) (arch : ιA → ℝ) (mult : ιA → ℕ) (fin : ιF → ℝ)
    (hG : 0 < G) (hlower : G ≤ x)
    (hupper : x ≤ G * ((∏ i, arch i ^ mult i) * ∏ j, fin j))
    (harch0 : ∀ i, 0 ≤ arch i) (harch1 : ∀ i, arch i ≤ 1)
    (i₀ : ιA) (hm0 : 0 < mult i₀) (hstrict : arch i₀ < 1)
    (hfin0 : ∀ j, 0 ≤ fin j) (hfin1 : ∀ j, fin j ≤ 1) : False := by
  have htail : (∏ i, arch i ^ mult i) * ∏ j, fin j < 1 :=
    weighted_specialCylinder_product_lt_one arch mult fin
      harch0 harch1 i₀ hm0 hstrict hfin0 hfin1
  exact separation_tail_contradiction hG hlower hupper htail

end TrackA_GarsiaTail

/-! ## 18B. Batched track B: finite prefix-address sums -/

namespace TrackB_PrefixAddress

/-- Finite prefix-address sum `d₀ + beta*d₁ + ... + beta^(n-1)*d_(n-1)`. -/
def addressPartial {R : Type*} [Semiring R]
    (beta : R) (digit : ℕ → R) (n : ℕ) : R :=
  Finset.sum (Finset.range n) (fun k => beta ^ k * digit k)

@[simp] theorem addressPartial_zero {R : Type*} [Semiring R]
    (beta : R) (digit : ℕ → R) : addressPartial beta digit 0 = 0 := by
  simp [addressPartial]

/-- Appending one digit gives the expected one-step recursion. -/
theorem addressPartial_succ {R : Type*} [Semiring R]
    (beta : R) (digit : ℕ → R) (n : ℕ) :
    addressPartial beta digit (n + 1) =
      addressPartial beta digit n + beta ^ n * digit n := by
  unfold addressPartial
  rw [Finset.sum_range_succ]

/-- Two address truncations with identical first `n` digits are equal. -/
theorem addressPartial_congr {R : Type*} [Semiring R]
    (beta : R) {d e : ℕ → R} {n : ℕ}
    (h : ∀ k, k < n → d k = e k) :
    addressPartial beta d n = addressPartial beta e n := by
  unfold addressPartial
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

/-- A constant zero digit sequence has zero address at every truncation. -/
@[simp] theorem addressPartial_zero_digits {R : Type*} [Semiring R]
    (beta : R) (n : ℕ) :
    addressPartial beta (fun _ => 0) n = 0 := by
  simp [addressPartial]

/-- Difference of finite address sums is the address sum of digit differences. -/
theorem addressPartial_sub
    {R : Type*} [Ring R]
    (beta : R) (d e : ℕ → R) (n : ℕ) :
    addressPartial beta d n - addressPartial beta e n =
      addressPartial beta (fun k => d k - e k) n := by
  unfold addressPartial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  exact (mul_sub (beta ^ k) (d k) (e k)).symm

/-- Scaling every digit scales the finite address. -/
theorem addressPartial_scale
    {R : Type*} [CommSemiring R]
    (beta c : R) (d : ℕ → R) (n : ℕ) :
    addressPartial beta (fun k => c * d k) n = c * addressPartial beta d n := by
  unfold addressPartial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Splitting a longer address at `m` isolates its tail. -/
theorem addressPartial_add_length
    {R : Type*} [Semiring R]
    (beta : R) (d : ℕ → R) (m n : ℕ) :
    addressPartial beta d (m + n) =
      addressPartial beta d m +
        beta ^ m * addressPartial beta (fun k => d (m + k)) n := by
  induction n with
  | zero => simp [addressPartial]
  | succ n ih =>
      rw [Nat.add_succ, addressPartial_succ, ih, addressPartial_succ]
      rw [mul_add, ← mul_assoc, ← pow_add]
      simp only [add_assoc]

/-- Extending by one zero digit leaves the finite address unchanged. -/
theorem addressPartial_succ_zero
    {R : Type*} [Semiring R]
    (beta : R) (d : ℕ → R) (n : ℕ) (hz : d n = 0) :
    addressPartial beta d (n + 1) = addressPartial beta d n := by
  rw [addressPartial_succ, hz, mul_zero, add_zero]

/-- If all digits before `n` vanish, the length-`n` address vanishes. -/
theorem addressPartial_eq_zero_of_prefix_zero
    {R : Type*} [Semiring R]
    (beta : R) (d : ℕ → R) (n : ℕ)
    (h : ∀ k, k < n → d k = 0) :
    addressPartial beta d n = 0 := by
  rw [addressPartial_congr beta (e := fun _ => 0) h]
  exact addressPartial_zero_digits beta n


/-- The one-digit partial address is exactly the first digit. -/
@[simp] theorem addressPartial_one {R : Type*} [Semiring R]
    (beta : R) (d : ℕ → R) :
    addressPartial beta d 1 = d 0 := by
  simp [addressPartial]

/-- Pointwise-equal digit streams have equal finite addresses. -/
theorem addressPartial_eq_of_pointwise {R : Type*} [Semiring R]
    (beta : R) {d e : ℕ → R}
    (h : ∀ k, d k = e k) (n : ℕ) :
    addressPartial beta d n = addressPartial beta e n := by
  apply addressPartial_congr
  intro k _
  exact h k

end TrackB_PrefixAddress

def intDigitPrefix (digit : ℕ → ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map digit

def intDigitAddressPartial (beta : ℝ) (digit : ℕ → ℤ) (n : ℕ) : ℝ :=
  TrackB_PrefixAddress.addressPartial beta (fun k => (digit k : ℝ)) n

theorem intDigitAddressPartial_eq_coeffListAddress
    (beta : ℝ) (digit : ℕ → ℤ) (n : ℕ) :
    intDigitAddressPartial beta digit n =
      coeffListAddress beta (intDigitPrefix digit n) := by
  induction n with
  | zero => simp [intDigitAddressPartial, intDigitPrefix,
      TrackB_PrefixAddress.addressPartial, coeffListAddress]
  | succ n ih =>
      unfold intDigitAddressPartial
      rw [TrackB_PrefixAddress.addressPartial_succ]
      have ih' : TrackB_PrefixAddress.addressPartial beta
          (fun k => (digit k : ℝ)) n =
          coeffListAddress beta (intDigitPrefix digit n) := ih
      rw [ih']
      rw [show intDigitPrefix digit (n + 1) =
          intDigitPrefix digit n ++ [digit n] by
            simp [intDigitPrefix, List.range_succ, List.map_append]]
      rw [coeffListAddress_append_singleton]
      simp [intDigitPrefix]

/-! ## 18C. Batched track C: concrete substitution occurrences -/

namespace TrackC_Occurrences

/-- A concrete occurrence of `a` in `sigma b`, with left and right contexts. -/
structure OccurrenceWitness {alpha : Type*} (sigma : Substitution alpha)
    (a b : alpha) where
  left : List alpha
  right : List alpha
  decomp : sigma b = left ++ a :: right

/-- Every witness really gives membership of the occurrence letter. -/
theorem occurrence_mem
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    a ∈ sigma b := by
  rw [o.decomp]
  simp

/-- The recorded left context is a prefix of the substituted word. -/
theorem occurrence_left_isPrefix
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left <+: sigma b := by
  refine ⟨a :: o.right, ?_⟩
  exact o.decomp.symm

/-- The left context followed by the occurrence letter is also a prefix. -/
theorem occurrence_left_letter_isPrefix
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left ++ [a] <+: sigma b := by
  refine ⟨o.right, ?_⟩
  rw [o.decomp]
  simp [List.append_assoc]

/-- Substitution iterates preserve the occurrence-prefix relation. -/
theorem occurrence_left_iterate_isPrefix
    {alpha : Type*}
    {sigma : Substitution alpha}
    {a b : alpha} (o : OccurrenceWitness sigma a b) (n : ℕ) :
    substituteWordIterate sigma n o.left <+:
      substituteWordIterate sigma n (sigma b) := by
  exact substituteWordIterate_prefix sigma (occurrence_left_isPrefix o) n

/-- A witnessed occurrence forces a positive incidence entry. -/
theorem incidence_pos_of_occurrence
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    0 < incidenceMatrix sigma a b := by
  rw [incidenceMatrix_apply]
  have hne : List.count a (sigma b) ≠ 0 := by
    intro hzero
    have hnot : a ∉ sigma b := (List.count_eq_zero).1 hzero
    exact hnot (occurrence_mem o)
  exact Nat.pos_of_ne_zero hne

/-- Incidence positivity is exactly occurrence membership. -/
theorem incidence_pos_iff_mem
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    0 < incidenceMatrix sigma a b ↔ a ∈ sigma b := by
  rw [incidenceMatrix_apply]
  constructor
  · intro hpos
    by_contra hnot
    have hzero : List.count a (sigma b) = 0 := (List.count_eq_zero).2 hnot
    omega
  · intro hmem
    have hne : List.count a (sigma b) ≠ 0 := by
      intro hzero
      have hnot : a ∉ sigma b := (List.count_eq_zero).1 hzero
      exact hnot hmem
    exact Nat.pos_of_ne_zero hne

/-- Every membership proof yields an occurrence witness by list decomposition. -/
theorem exists_occurrenceWitness_of_mem
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (h : a ∈ sigma b) :
    Nonempty (OccurrenceWitness sigma a b) := by
  rw [List.mem_iff_getElem] at h
  rcases h with ⟨i, hi, hai⟩
  let left := (sigma b).take i
  let right := (sigma b).drop (i + 1)
  have hsplit : sigma b = left ++ a :: right := by
    subst a
    simp [left, right, List.take_append_drop]
  exact ⟨⟨left, right, hsplit⟩⟩

/-- Membership and existence of an explicit occurrence decomposition are equivalent. -/
theorem mem_iff_nonempty_occurrenceWitness
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha} :
    a ∈ sigma b ↔ Nonempty (OccurrenceWitness sigma a b) := by
  constructor
  · exact exists_occurrenceWitness_of_mem
  · rintro ⟨o⟩
    exact occurrence_mem o

/-- Positive incidence entries are exactly explicitly witnessed occurrences. -/
theorem incidence_pos_iff_nonempty_occurrenceWitness
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    0 < incidenceMatrix sigma a b ↔ Nonempty (OccurrenceWitness sigma a b) := by
  rw [incidence_pos_iff_mem, mem_iff_nonempty_occurrenceWitness]



/-- Zero incidence is exactly absence of the corresponding letter. -/
theorem incidence_eq_zero_iff_not_mem
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    incidenceMatrix sigma a b = 0 ↔ a ∉ sigma b := by
  rw [incidenceMatrix_apply]
  exact List.count_eq_zero

/-- Positive incidence is equivalent to existence of an explicit occurrence witness. -/
theorem incidence_pos_iff_occurrenceWitness
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    0 < incidenceMatrix sigma a b ↔ Nonempty (OccurrenceWitness sigma a b) := by
  constructor
  · intro h
    exact exists_occurrenceWitness_of_mem ((incidence_pos_iff_mem).1 h)
  · rintro ⟨o⟩
    exact incidence_pos_of_occurrence o

/-- Absence of an occurrence witness is equivalent to a zero incidence entry. -/
theorem no_occurrenceWitness_iff_incidence_eq_zero
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    (¬ Nonempty (OccurrenceWitness sigma a b)) ↔ incidenceMatrix sigma a b = 0 := by
  constructor
  · intro hnone
    by_contra hne
    have hpos : 0 < incidenceMatrix sigma a b := Nat.pos_of_ne_zero hne
    exact hnone ((incidence_pos_iff_occurrenceWitness).1 hpos)
  · intro hzero hocc
    have hpos := (incidence_pos_iff_occurrenceWitness).2 hocc
    omega


/-- Nonzero incidence is equivalent to an explicit occurrence witness over naturals. -/
theorem incidence_ne_zero_iff_occurrenceWitness
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    incidenceMatrix sigma a b ≠ 0 ↔ Nonempty (OccurrenceWitness sigma a b) := by
  constructor
  · intro hne
    exact (incidence_pos_iff_occurrenceWitness).1 (Nat.pos_of_ne_zero hne)
  · intro hocc
    exact Nat.ne_of_gt ((incidence_pos_iff_occurrenceWitness).2 hocc)

end TrackC_Occurrences

/-! ## 18D. Batched track D: return-time sets and enumerations -/

namespace TrackD_ReturnTimes

/-- Return-time set of a point to a set under a self-map. -/
def returnTimeSet {Omega : Type*} (f : Omega → Omega) (A : Set Omega) (x : Omega) : Set ℕ :=
  {n | f^[n] x ∈ A}

@[simp] theorem mem_returnTimeSet_iff
    {Omega : Type*} (f : Omega → Omega) (A : Set Omega) (x : Omega) (n : ℕ) :
    n ∈ returnTimeSet f A x ↔ f^[n] x ∈ A := Iff.rfl

/-- A complete return enumeration has exactly the return-time set as range. -/
theorem range_eq_returnTimeSet_of_complete
    {Omega : Type*} {f : Omega → Omega} {A : Set Omega} {x : Omega}
    {N : ℕ → ℕ}
    (hN : ∀ n, f^[n] x ∈ A ↔ ∃ k, N k = n) :
    Set.range N = returnTimeSet f A x := by
  ext n
  constructor
  · rintro ⟨k, rfl⟩
    exact (hN (N k)).2 ⟨k, rfl⟩
  · intro hn
    exact (hN n).1 hn

/-- Strictly increasing complete return enumerations are injective. -/
theorem completeReturnEnumeration_injective
    {N : ℕ → ℕ} (hmono : StrictMono N) : Function.Injective N :=
  hmono.injective

/-- A complete strict enumeration contains every return time exactly once. -/
theorem existsUnique_index_of_complete_strictMono
    {P : ℕ → Prop} {N : ℕ → ℕ}
    (hmono : StrictMono N)
    (hcomplete : ∀ n, P n → ∃ k, N k = n)
    {n : ℕ} (hn : P n) :
    ∃! k, N k = n := by
  rcases hcomplete n hn with ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  intro j hj
  exact hmono.injective (hj.trans hk.symm)

/-- Successive return times in a strict enumeration are genuinely separated. -/
theorem returnEnumeration_step_lt
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    N k < N (k + 1) := by
  exact hmono (Nat.lt_succ_self k)

/-- A strict natural-number enumeration grows at least as fast as the identity. -/
theorem returnEnumeration_index_le_time
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    k ≤ N k := by
  exact hmono.id_le k

/-- A later enumeration index gives a later return time. -/
theorem returnEnumeration_lt_of_index_lt
    {N : ℕ → ℕ} (hmono : StrictMono N) {j k : ℕ} (hjk : j < k) :
    N j < N k := hmono hjk



/-- A strict return enumeration has no repeated values at distinct indices. -/
theorem strict_return_ne_of_lt
    {N : ℕ → ℕ} (hmono : StrictMono N) {i j : ℕ} (hij : i < j) :
    N i ≠ N j := by
  exact ne_of_lt (hmono hij)

/-- Every strict return enumeration advances by at least one at each step. -/
theorem strict_return_succ_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    N k + 1 ≤ N (k + 1) := by
  exact Nat.succ_le_of_lt (hmono (Nat.lt_succ_self k))

end TrackD_ReturnTimes

/-! ## 18E. Batched track E: rectangular factorization consequences -/

namespace TrackE_Factorization

variable {iota kappa R : Type*}
variable [Fintype iota] [Fintype kappa]
variable [DecidableEq iota] [DecidableEq kappa]
variable [CommSemiring R]

/-- If `A = U*V` and `M = V*U`, powers intertwine through `U` and `V`. -/
theorem rectangular_power_intertwine
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    (U * V) ^ (n + 1) = U * (V * U) ^ n * V := by
  exact occurrence_pow_succ U V n

/-- The dual power intertwining identity. -/
theorem rectangular_power_intertwine_dual
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    (V * U) ^ (n + 1) = V * (U * V) ^ n * U := by
  exact substitution_pow_succ U V n

/-- Named occurrence/substitution matrices inherit the same power identity. -/
theorem named_occurrence_power
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    occurrenceMatrix U V ^ (n + 1) =
      U * substitutionMatrix U V ^ n * V := by
  exact occurrenceMatrix_pow_succ U V n

/-- Dual named-matrix power identity. -/
theorem named_substitution_power
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    substitutionMatrix U V ^ (n + 1) =
      V * occurrenceMatrix U V ^ n * U := by
  exact substitutionMatrix_pow_succ U V n

end TrackE_Factorization



/-! ## 18F. Batched track F: matrix support consequences -/

namespace TrackF_MatrixSupport

/-- Entrywise strict positivity predicate for a square matrix. -/
def MatrixStrictPositive {ι R : Type*} [Zero R] [LT R]
    (A : Matrix ι ι R) : Prop := ∀ i j, 0 < A i j

/-- Entrywise nonnegativity predicate for a rectangular matrix. -/
def MatrixNonnegative {ι κ R : Type*} [Zero R] [LE R]
    (A : Matrix ι κ R) : Prop := ∀ i j, 0 ≤ A i j

/-- Strict positivity immediately gives nonzeroness of every entry over naturals. -/
theorem nat_entry_ne_zero_of_strictPositive
    {ι : Type*} {A : Matrix ι ι ℕ}
    (hA : MatrixStrictPositive A) (i j : ι) :
    A i j ≠ 0 := by
  exact Nat.ne_of_gt (hA i j)

/-- A positive natural entry is at least one. -/
theorem one_le_nat_entry_of_strictPositive
    {ι : Type*} {A : Matrix ι ι ℕ}
    (hA : MatrixStrictPositive A) (i j : ι) :
    1 ≤ A i j := by
  exact hA i j

end TrackF_MatrixSupport

/-! ## 19A. Parallel track: quantitative finite prefix-address bounds -/

namespace TrackG_AddressBounds

/-- The recursive geometric majorant is the finite geometric sum: one more
term adds exactly `r^n`. -/
theorem geometricBound_succ_eq_add_pow
    (r : ℝ) : ∀ n, geometricBound r (n + 1) = geometricBound r n + r ^ n := by
  intro n
  induction n with
  | zero => simp [geometricBound]
  | succ n ih =>
      change 1 + r * geometricBound r (n + 1) =
        geometricBound r (n + 1) + r ^ (n + 1)
      nth_rewrite 1 [ih]
      change 1 + r * (geometricBound r n + r ^ n) =
        1 + r * geometricBound r n + r ^ (n + 1)
      rw [pow_succ]
      ring

/-- Finite real prefix addresses with nonnegative contraction base and bounded
absolute digits have the standard geometric majorant. -/
theorem abs_addressPartial_le_geometric
    {beta r D : ℝ} (hbeta0 : 0 ≤ beta) (hbetar : beta ≤ r)
    (hr0 : 0 ≤ r)
    (digit : ℕ → ℝ) (hdigit : ∀ k, |digit k| ≤ D) :
    ∀ n, |TrackB_PrefixAddress.addressPartial beta digit n| ≤
      D * geometricBound r n := by
  intro n
  induction n with
  | zero => simp [TrackB_PrefixAddress.addressPartial, geometricBound]
  | succ n ih =>
      rw [TrackB_PrefixAddress.addressPartial_succ]
      have hpow : beta ^ n ≤ r ^ n := pow_le_pow_left₀ hbeta0 hbetar n
      have hbpow0 : 0 ≤ beta ^ n := pow_nonneg hbeta0 n
      have hrpow0 : 0 ≤ r ^ n := pow_nonneg hr0 n
      have hterm : |beta ^ n * digit n| ≤ r ^ n * D := by
        rw [abs_mul, abs_of_nonneg hbpow0]
        exact mul_le_mul hpow (hdigit n) (abs_nonneg _) hrpow0
      calc
        |TrackB_PrefixAddress.addressPartial beta digit n + beta ^ n * digit n|
            ≤ |TrackB_PrefixAddress.addressPartial beta digit n| + |beta ^ n * digit n| := abs_add_le _ _
        _ ≤ D * geometricBound r n + r ^ n * D := add_le_add ih hterm
        _ = D * (geometricBound r n + r ^ n) := by ring
        _ = D * geometricBound r (n + 1) := by rw [geometricBound_succ_eq_add_pow]

/-- Under a strict contraction, every finite prefix address is uniformly
bounded by the infinite geometric majorant. -/
theorem abs_addressPartial_le_inv_one_sub
    {beta r D : ℝ} (hbeta0 : 0 ≤ beta) (hbetar : beta ≤ r)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hD0 : 0 ≤ D)
    (digit : ℕ → ℝ) (hdigit : ∀ k, |digit k| ≤ D) (n : ℕ) :
    |TrackB_PrefixAddress.addressPartial beta digit n| ≤ D * (1 - r)⁻¹ := by
  exact le_trans
    (abs_addressPartial_le_geometric hbeta0 hbetar hr0 digit hdigit n)
    (mul_le_mul_of_nonneg_left (geometricBound_le_inv_one_sub hr0 hr1 n) hD0)

/-- The difference between two successive finite addresses is exactly the new
scaled digit. -/
theorem addressPartial_succ_sub
    {R : Type*} [Ring R] (beta : R) (digit : ℕ → R) (n : ℕ) :
    TrackB_PrefixAddress.addressPartial beta digit (n + 1) -
      TrackB_PrefixAddress.addressPartial beta digit n = beta ^ n * digit n := by
  rw [TrackB_PrefixAddress.addressPartial_succ]
  abel

/-- If the new digit vanishes, the finite address is unchanged at that step. -/
theorem addressPartial_succ_eq_of_digit_eq_zero
    {R : Type*} [Semiring R] (beta : R) (digit : ℕ → R) (n : ℕ)
    (hz : digit n = 0) :
    TrackB_PrefixAddress.addressPartial beta digit (n + 1) =
      TrackB_PrefixAddress.addressPartial beta digit n := by
  rw [TrackB_PrefixAddress.addressPartial_succ, hz]
  simp

end TrackG_AddressBounds

/-! ## 19B. Parallel track: stronger occurrence-prefix geometry -/

namespace TrackH_OccurrenceGeometry

open TrackC_Occurrences

/-- The left context of an occurrence is strictly shorter than the substituted
word containing that occurrence. -/
theorem occurrence_left_length_lt
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left.length < (sigma b).length := by
  rw [o.decomp]
  simp

/-- Hence the left occurrence context is a proper prefix, not the whole word. -/
theorem occurrence_left_ne_word
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left ≠ sigma b := by
  intro h
  have hlt := occurrence_left_length_lt o
  rw [h] at hlt
  exact (Nat.lt_irrefl _ hlt)

/-- Package the prefix and strictness facts used by the prefix automaton. -/
theorem occurrence_left_properPrefix
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left <+: sigma b ∧ o.left ≠ sigma b := by
  exact ⟨occurrence_left_isPrefix o, occurrence_left_ne_word o⟩

/-- The context ending at the occurrence letter is nonempty. -/
theorem occurrence_left_letter_ne_nil
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left ++ [a] ≠ [] := by
  simp

/-- The occurrence letter itself lies immediately after the left context. -/
theorem occurrence_letter_mem_left_append
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    a ∈ o.left ++ [a] := by
  simp

/-- The left context followed by the occurrence letter is itself a prefix of
the substituted word. -/
theorem occurrence_left_letter_isPrefix
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left ++ [a] <+: sigma b :=
  TrackC_Occurrences.occurrence_left_letter_isPrefix o

end TrackH_OccurrenceGeometry

/-! ## 19C. Parallel track: unboundedness of strict return enumerations -/

namespace TrackI_ReturnGrowth

open TrackD_ReturnTimes

/-- A strict natural return enumeration is unbounded. -/
theorem strict_return_unbounded
    {N : ℕ → ℕ} (hmono : StrictMono N) (m : ℕ) :
    ∃ k, m ≤ N k := by
  exact ⟨m, returnEnumeration_index_le_time hmono m⟩

/-- Every cutoff is eventually exceeded strictly. -/
theorem strict_return_eventually_gt
    {N : ℕ → ℕ} (hmono : StrictMono N) (m : ℕ) :
    ∃ k, m < N k := by
  refine ⟨m + 1, ?_⟩
  have hle : m + 1 ≤ N (m + 1) := returnEnumeration_index_le_time hmono (m + 1)
  omega

/-- Values of a strict return enumeration grow by at least the index offset. -/
theorem strict_return_ge_offset
    {N : ℕ → ℕ} (hmono : StrictMono N) (k t : ℕ) :
    N k + t ≤ N (k + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hstep : N (k + t) + 1 ≤ N (k + t + 1) :=
        strict_return_succ_le hmono (k + t)
      have hs : N k + t + 1 ≤ N (k + t) + 1 := Nat.succ_le_succ ih
      calc
        N k + (t + 1) = N k + t + 1 := by omega
        _ ≤ N (k + t) + 1 := hs
        _ ≤ N (k + t + 1) := hstep
        _ = N (k + (t + 1)) := by simp [Nat.add_assoc]

/-- A later return index is separated by at least the same numerical gap. -/
theorem strict_return_gap
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} (hkl : k ≤ l) :
    N k + (l - k) ≤ N l := by
  calc
    N k + (l - k) ≤ N (k + (l - k)) :=
      strict_return_ge_offset hmono k (l - k)
    _ = N l := by rw [Nat.add_sub_of_le hkl]

end TrackI_ReturnGrowth

/-! ## 19D. Parallel track: matrix support closure -/

namespace TrackJ_MatrixSupportClosure

open TrackF_MatrixSupport

/-- Strict positivity implies entrywise nonnegativity over naturals. -/
theorem strictPositive_nat_nonnegative
    {iota : Type*} {A : Matrix iota iota ℕ}
    (_hA : MatrixStrictPositive A) : MatrixNonnegative A := by
  intro i j
  exact Nat.zero_le _

/-- Every entry of a strictly positive natural matrix is at least one. -/
theorem strictPositive_nat_one_le
    {iota : Type*} {A : Matrix iota iota ℕ}
    (hA : MatrixStrictPositive A) : ∀ i j, 1 ≤ A i j := by
  intro i j
  exact hA i j

/-- Equality of matrices transports strict positivity. -/
theorem strictPositive_of_eq
    {iota R : Type*} [Zero R] [LT R]
    {A B : Matrix iota iota R} (hAB : A = B)
    (hA : MatrixStrictPositive A) : MatrixStrictPositive B := by
  simpa [hAB] using hA

/-- Strict positivity is symmetric under a matrix equality. -/
theorem strictPositive_iff_of_eq
    {iota R : Type*} [Zero R] [LT R]
    {A B : Matrix iota iota R} (hAB : A = B) :
    MatrixStrictPositive A ↔ MatrixStrictPositive B := by
  constructor
  · exact strictPositive_of_eq hAB
  · exact strictPositive_of_eq hAB.symm

end TrackJ_MatrixSupportClosure

/-! ## 19E. Parallel track: complete return enumerations as order embeddings -/

namespace TrackK_ReturnEmbedding

/-- A strict return enumeration gives an order embedding of indices into times. -/
def strictReturnOrderEmbedding
    {N : ℕ → ℕ} (hmono : StrictMono N) : ℕ ↪o ℕ where
  toFun := N
  inj' := hmono.injective
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      by_contra hnot
      have hba : b < a := Nat.lt_of_not_ge hnot
      exact (not_lt_of_ge hab) (hmono hba)
    · intro hab
      exact hmono.monotone hab

@[simp] theorem strictReturnOrderEmbedding_apply
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    strictReturnOrderEmbedding hmono k = N k := by
  rfl

/-- The order embedding reflects strict inequalities as well. -/
theorem strictReturnOrderEmbedding_lt_iff
    {N : ℕ → ℕ} (hmono : StrictMono N) (a b : ℕ) :
    strictReturnOrderEmbedding hmono a < strictReturnOrderEmbedding hmono b ↔ a < b := by
  exact hmono.lt_iff_lt

end TrackK_ReturnEmbedding

/-! ## 19F. Constructive rational machine layer

The semantic Garsia statements above deliberately live over `ℝ` and number
fields.  They are not executable machine data.  The finite arithmetic consumed
by the constructor is kept separately over `ℚ`: equality, order, division by
nonzero numerals, and all finite sums/products are decidable.  Downstream
machines should use these declarations and provide the analytic embedding as
a separate correctness theorem.
-/

namespace ConstructiveQ

variable {α : Type*} [Fintype α] [DecidableEq α]

def weightedParikhQ (weight : α → ℚ) (w : List α) : ℚ :=
  ∑ a, (parikh w a : ℚ) * weight a

theorem weightedParikhQ_append (weight : α → ℚ) (u v : List α) :
    weightedParikhQ weight (u ++ v) =
      weightedParikhQ weight u + weightedParikhQ weight v := by
  simp [weightedParikhQ, parikh, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

def intPairingQ (weight : α → ℚ) (w : α → ℤ) : ℚ :=
  ∑ a, (w a : ℚ) * weight a

theorem intPairingQ_neg_of_nonpos_of_ne_zero
    (weight : α → ℚ) (hweight : ∀ a, 0 < weight a)
    {w : α → ℤ} (hw : ∀ a, w a ≤ 0) (hne : ∃ a, w a ≠ 0) :
    intPairingQ weight w < 0 := by
  rcases hne with ⟨a, ha⟩
  have hwa : w a < 0 := lt_of_le_of_ne (hw a) ha
  unfold intPairingQ
  have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset α))
    (f := fun b => (w b : ℚ) * weight b) (g := fun _ => (0 : ℚ))
    (fun b _ => mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast hw b) (hweight b).le)
    ⟨a, Finset.mem_univ _, mul_neg_of_neg_of_pos
      (by exact_mod_cast hwa) (hweight a)⟩
  simpa using hsum

def specialCylinderArchBracketQ
    (rho Bsec Crecip : ℚ) (m ell : ℕ) : ℚ :=
  2 * rho ^ ell * Bsec * Crecip ^ m + rho

def specialCylinderFiniteBracketQ (ell : ℕ) : ℚ :=
  2 * ((1 / 2 : ℚ) ^ ell) + (1 / 2 : ℚ)

theorem specialCylinderFiniteBracketQ_lt_one
    {ell : ℕ} (hell : 3 ≤ ell) :
    specialCylinderFiniteBracketQ ell < 1 := by
  unfold specialCylinderFiniteBracketQ
  have hpow : ((1 / 2 : ℚ) ^ ell) ≤ ((1 / 2 : ℚ) ^ (3 : ℕ)) := by
    exact (pow_le_pow_iff_right_of_lt_one₀
      (a := (1 / 2 : ℚ)) (by norm_num) (by norm_num)).2 hell
  norm_num at hpow ⊢
  linarith

end ConstructiveQ


/-! ## 20A. Parallel track: additional address identities -/

namespace TrackL_AddressConsequences

open TrackB_PrefixAddress

/-- Appending one zero digit does not change a finite prefix address. -/
theorem addressPartial_succ_zero
    {R : Type*} [Semiring R] (beta : R) (digit : ℕ → R) (n : ℕ)
    (hz : digit n = 0) :
    addressPartial beta digit (n + 1) = addressPartial beta digit n :=
  TrackB_PrefixAddress.addressPartial_succ_zero beta digit n hz

/-- If every digit before `n` is zero, then the length-`n` address is zero. -/
theorem addressPartial_eq_zero_of_range_zero
    {R : Type*} [Semiring R] (beta : R) (digit : ℕ → R) {n : ℕ}
    (hz : ∀ k < n, digit k = 0) :
    addressPartial beta digit n = 0 := by
  exact addressPartial_eq_zero_of_prefix_zero beta digit n hz

end TrackL_AddressConsequences

/-! ## 20B. Parallel track: occurrence-context length identities -/

namespace TrackM_OccurrenceLengths

open TrackC_Occurrences

/-- An occurrence decomposition gives the exact substituted-word length. -/
theorem occurrence_length_decomposition
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    (sigma b).length = o.left.length + 1 + o.right.length := by
  rw [o.decomp]
  simp [Nat.add_comm, Nat.add_left_comm]

/-- The left context is strictly shorter than the substituted word. -/
theorem occurrence_left_length_lt
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left.length < (sigma b).length :=
  TrackH_OccurrenceGeometry.occurrence_left_length_lt o

/-- The occurrence letter closes a nonempty prefix of the substituted word. -/
theorem occurrence_left_letter_length_pos
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    0 < (o.left ++ [a]).length := by
  simp

end TrackM_OccurrenceLengths

/-! ## 20C. Parallel track: return-enumeration comparison -/

namespace TrackN_ReturnComparison

/-- Strict monotonicity reflects strict order on natural indices. -/
theorem strictMono_lt_iff
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} :
    N k < N l ↔ k < l := by
  constructor
  · intro h
    by_contra hnot
    have hlk : l ≤ k := Nat.le_of_not_gt hnot
    exact (not_lt_of_ge (hmono.monotone hlk)) h
  · intro hkl
    exact hmono hkl

/-- Strict monotonicity reflects weak order on natural indices. -/
theorem strictMono_le_iff
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} :
    N k ≤ N l ↔ k ≤ l := by
  constructor
  · intro h
    by_contra hnot
    have hlk : l < k := Nat.lt_of_not_ge hnot
    exact (not_lt_of_ge h) (hmono hlk)
  · intro hkl
    exact hmono.monotone hkl

end TrackN_ReturnComparison


/-! ## 21A. Parallel track: address truncation and agreement -/

namespace TrackO_AddressAgreement

open TrackB_PrefixAddress

/-- If two digit streams agree below `n`, their length-`n` finite addresses agree. -/
theorem addressPartial_eq_of_eq_on_lt
    {R : Type*} [Semiring R] (beta : R) {d e : ℕ → R} {n : ℕ}
    (h : ∀ k < n, d k = e k) :
    addressPartial beta d n = addressPartial beta e n := by
  apply addressPartial_congr
  intro k hk
  exact h k hk

/-- Agreement below a larger cutoff implies agreement at every smaller address. -/
theorem addressPartial_eq_of_eq_on_prefix
    {R : Type*} [Semiring R] (beta : R) {d e : ℕ → R} {m n : ℕ}
    (hmn : m ≤ n) (h : ∀ k < n, d k = e k) :
    addressPartial beta d m = addressPartial beta e m := by
  apply addressPartial_eq_of_eq_on_lt beta
  intro k hk
  exact h k (lt_of_lt_of_le hk hmn)

/-- A stream that vanishes below `n` has zero length-`n` address. -/
theorem addressPartial_zero_of_vanishes
    {R : Type*} [Semiring R] (beta : R) {d : ℕ → R} {n : ℕ}
    (h : ∀ k < n, d k = 0) :
    addressPartial beta d n = 0 := by
  exact TrackL_AddressConsequences.addressPartial_eq_zero_of_range_zero beta d h

end TrackO_AddressAgreement

/-! ## 21B. Parallel track: occurrence contexts and Parikh decomposition -/

namespace TrackP_OccurrenceParikh

open TrackC_Occurrences

/-- The Parikh vector of a substituted word splits across an occurrence context. -/
theorem parikh_occurrence_decomposition
    {alpha : Type*} [DecidableEq alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    parikh (sigma b) = parikh o.left + parikh [a] + parikh o.right := by
  rw [o.decomp]
  funext c
  rw [parikh_append]
  by_cases hca : c = a
  · subst c
    simp [parikh, Nat.add_comm, Nat.add_left_comm]
  · have hac : a ≠ c := fun h => hca h.symm
    simp [parikh, hac]

/-- The occurrence letter contributes at least one to its incidence entry. -/
theorem one_le_incidence_of_occurrence
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    1 ≤ incidenceMatrix sigma a b := by
  have hmem : a ∈ sigma b := occurrence_mem o
  have hne : incidenceMatrix sigma a b ≠ 0 := by
    exact (TrackC_Occurrences.incidence_ne_zero_iff_occurrenceWitness).2 ⟨o⟩
  omega

end TrackP_OccurrenceParikh

/-! ## 21C. Parallel track: return enumeration interval control -/

namespace TrackQ_ReturnIntervals

/-- Strictly increasing natural enumerations preserve closed interval inclusion. -/
theorem strictMono_interval_bounds
    {N : ℕ → ℕ} (hmono : StrictMono N) {a k b : ℕ}
    (hak : a ≤ k) (hkb : k ≤ b) :
    N a ≤ N k ∧ N k ≤ N b := by
  exact ⟨hmono.monotone hak, hmono.monotone hkb⟩

/-- Distinct indices of a strict return enumeration give distinct return times. -/
theorem strictMono_ne_iff
    {N : ℕ → ℕ} (hmono : StrictMono N) {a b : ℕ} :
    N a ≠ N b ↔ a ≠ b := by
  constructor
  · intro h hEq
    exact h (congrArg N hEq)
  · intro h
    exact hmono.injective.ne h

/-- A positive index gap forces a positive time gap. -/
theorem strict_return_positive_gap
    {N : ℕ → ℕ} (hmono : StrictMono N) {k t : ℕ} (ht : 0 < t) :
    N k < N (k + t) := by
  apply hmono
  omega

end TrackQ_ReturnIntervals

/-! ## 21D. Parallel track: matrix factorization support consequences -/

namespace TrackR_FactorSupport

open TrackE_Factorization

/-- The `UV` power identity at exponent one is the defining product. -/
theorem occurrence_power_one
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) :
    (U * V) ^ 1 = U * V := by
  simp

/-- The `VU` power identity at exponent one is likewise the defining product. -/
theorem substitution_power_one
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) :
    (V * U) ^ 1 = V * U := by
  simp

/-- Equality of a factored occurrence matrix transports every natural power. -/
theorem occurrence_matrix_power_congr
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    {A : Matrix iota iota R} (U : Matrix iota kappa R) (V : Matrix kappa iota R)
    (hA : A = U * V) (n : ℕ) :
    A ^ n = (U * V) ^ n := by
  rw [hA]

end TrackR_FactorSupport


/-! ## 22A. Parallel track: address tails and one-step control -/

namespace TrackS_AddressTails

open TrackB_PrefixAddress

/-- Extending a finite address by one digit changes it by exactly one weighted digit. -/
theorem addressPartial_succ_sub
    {R : Type*} [Ring R] (beta : R) (digit : ℕ → R) (n : ℕ) :
    addressPartial beta digit (n + 1) - addressPartial beta digit n =
      beta ^ n * digit n :=
  TrackG_AddressBounds.addressPartial_succ_sub beta digit n

/-- If the next digit vanishes, the finite address does not change. -/
theorem addressPartial_succ_eq_of_digit_zero
    {R : Type*} [Semiring R] (beta : R) (digit : ℕ → R) {n : ℕ}
    (hzero : digit n = 0) :
    addressPartial beta digit (n + 1) = addressPartial beta digit n :=
  TrackG_AddressBounds.addressPartial_succ_eq_of_digit_eq_zero beta digit n hzero

/-- Agreement on the first `n+1` digits implies agreement of the one-step increments. -/
theorem address_increment_eq_of_eq
    {R : Type*} [Semiring R] (beta : R) {d e : ℕ → R} {n : ℕ}
    (h : d n = e n) :
    beta ^ n * d n = beta ^ n * e n := by
  rw [h]

end TrackS_AddressTails

/-! ## 22B. Parallel track: occurrence-count consequences -/

namespace TrackT_OccurrenceCounts

open TrackC_Occurrences

/-- An explicit occurrence witness forces the corresponding count to be positive. -/
theorem count_pos_of_occurrence
    {alpha : Type*} [DecidableEq alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    0 < (sigma b).count a := by
  have hne : (sigma b).count a ≠ 0 := by
    intro hz
    have hnot : a ∉ sigma b := by
      exact (List.count_eq_zero).mp hz
    exact hnot (occurrence_mem o)
  exact Nat.pos_of_ne_zero hne

/-- The incidence entry attached to an occurrence is positive. -/
theorem incidence_pos_of_occurrence
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    0 < incidenceMatrix sigma a b :=
  TrackC_Occurrences.incidence_pos_of_occurrence o

/-- If an incidence entry is zero, there can be no explicit occurrence witness. -/
theorem no_occurrence_of_incidence_zero
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (hzero : incidenceMatrix sigma a b = 0) :
    ¬ Nonempty (OccurrenceWitness sigma a b) :=
  fun hex => by
    rcases hex with ⟨o⟩
    exact (ne_of_gt (TrackC_Occurrences.incidence_pos_of_occurrence o)) hzero

end TrackT_OccurrenceCounts

/-! ## 22C. Parallel track: quantitative return gaps -/

namespace TrackU_ReturnGaps

/-- Strict natural return enumerations advance by at least one per index step. -/
theorem strictMono_add_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k t : ℕ) :
    N k + t ≤ N (k + t) := by
  exact TrackI_ReturnGrowth.strict_return_ge_offset hmono k t

/-- A positive index offset gives a strict increase in return time. -/
theorem strictMono_add_lt
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) {t : ℕ} (ht : 0 < t) :
    N k < N (k + t) := by
  exact hmono (Nat.lt_add_of_pos_right ht)

/-- Every return time lies below the return time at any later index. -/
theorem strictMono_le_later
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} (hkl : k ≤ l) :
    N k ≤ N l := by
  exact hmono.monotone hkl

end TrackU_ReturnGaps

/-! ## 22D. Parallel track: factorized-power consequences -/

namespace TrackV_FactorizedPowers

/-- The `UV` power identity at successor exponent, exposed under the occurrence-matrix name. -/
theorem occurrence_power_factorization
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    (U * V) ^ (n + 1) = U * (V * U) ^ n * V := by
  exact occurrence_pow_succ U V n

/-- The dual `VU` power identity. -/
theorem substitution_power_factorization
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) (n : ℕ) :
    (V * U) ^ (n + 1) = V * (U * V) ^ n * U := by
  exact substitution_pow_succ U V n

end TrackV_FactorizedPowers


/-! ## 23A. Parallel track: occurrence support consequences -/

namespace TrackW_OccurrenceSupport

open TrackC_Occurrences

/-- An explicit occurrence forces a nonzero incidence entry. -/
theorem incidence_ne_zero_of_occurrence
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    incidenceMatrix sigma a b ≠ 0 := by
  have hpos : 0 < incidenceMatrix sigma a b :=
    incidence_pos_of_occurrence o
  omega

/-- Zero incidence excludes every explicit occurrence decomposition. -/
theorem no_occurrence_of_incidence_zero
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha}
    (hzero : incidenceMatrix sigma a b = 0) :
    ¬ Nonempty (OccurrenceWitness sigma a b) :=
  TrackT_OccurrenceCounts.no_occurrence_of_incidence_zero hzero

end TrackW_OccurrenceSupport

/-! ## 23B. Parallel track: low powers of the rectangular factorization -/

namespace TrackX_FactorizedLowPowers

/-- The first nontrivial `UV` factorization. -/
theorem occurrence_power_two
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) :
    (U * V) ^ 2 = U * (V * U) * V := by
  simpa using occurrence_pow_succ U V 1

/-- The symmetric first nontrivial `VU` factorization. -/
theorem substitution_power_two
    {iota kappa R : Type*}
    [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    [CommSemiring R]
    (U : Matrix iota kappa R) (V : Matrix kappa iota R) :
    (V * U) ^ 2 = V * (U * V) * U := by
  simpa using substitution_pow_succ U V 1

end TrackX_FactorizedLowPowers

/-! ## 23C. Parallel track: strict gaps in return enumerations -/

namespace TrackY_ReturnStrictGaps

/-- Distinct ordered return indices give a strictly positive time gap. -/
theorem return_gap_pos
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} (hkl : k < l) :
    0 < N l - N k := by
  have htime : N k < N l := hmono hkl
  omega

/-- Consecutive return times differ by at least one. -/
theorem return_succ_gap_one_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    1 ≤ N (k + 1) - N k := by
  have htime : N k < N (k + 1) := hmono (by omega)
  omega

end TrackY_ReturnStrictGaps


/-! ## 24A. Parallel track: address truncation consequences -/

namespace TrackZ_AddressTruncation

open TrackB_PrefixAddress

/-- If all digits from `m` through `m+n-1` vanish, extending from `m` by `n` changes nothing. -/
theorem addressPartial_add_eq_of_tail_zero
    {R : Type*} [Semiring R] (beta : R) (digit : ℕ → R)
    {m n : ℕ} (hzero : ∀ k < n, digit (m + k) = 0) :
    addressPartial beta digit (m + n) = addressPartial beta digit m := by
  rw [addressPartial_add_length]
  have hz : addressPartial beta (fun k => digit (m + k)) n = 0 := by
    apply TrackO_AddressAgreement.addressPartial_zero_of_vanishes beta
    intro k hk
    exact hzero k hk
  rw [hz, mul_zero, add_zero]

/-- Two streams agreeing on an initial segment have the same truncated address there. -/
theorem addressPartial_eq_of_prefix_agreement
    {R : Type*} [Semiring R] (beta : R) {d e : ℕ → R} {n : ℕ}
    (h : ∀ k < n, d k = e k) :
    addressPartial beta d n = addressPartial beta e n := by
  exact TrackO_AddressAgreement.addressPartial_eq_of_eq_on_lt beta h

end TrackZ_AddressTruncation

/-! ## 24B. Parallel track: occurrence support equivalence -/

namespace TrackAA_OccurrenceSupportEquiv

open TrackC_Occurrences

/-- Nonzero incidence is equivalent to existence of an explicit occurrence decomposition. -/
theorem incidence_ne_zero_iff_occurrence_nonempty
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    incidenceMatrix sigma a b ≠ 0 ↔ Nonempty (OccurrenceWitness sigma a b) := by
  exact TrackC_Occurrences.incidence_ne_zero_iff_occurrenceWitness

/-- Zero incidence is equivalent to the absence of every explicit occurrence decomposition. -/
theorem incidence_eq_zero_iff_no_occurrence
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    incidenceMatrix sigma a b = 0 ↔ ¬ Nonempty (OccurrenceWitness sigma a b) := by
  constructor
  · exact TrackW_OccurrenceSupport.no_occurrence_of_incidence_zero
  · intro hno
    by_contra hne
    exact hno ((incidence_ne_zero_iff_occurrence_nonempty).1 hne)

end TrackAA_OccurrenceSupportEquiv

/-! ## 24C. Parallel track: return enumeration separation -/

namespace TrackAB_ReturnSeparation

/-- A strict natural enumeration separates indices by at least their index gap. -/
theorem return_gap_lower_bound
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} (hkl : k ≤ l) :
    N k + (l - k) ≤ N l := by
  have hsum : k + (l - k) = l := Nat.add_sub_of_le hkl
  calc
    N k + (l - k) ≤ N (k + (l - k)) :=
      TrackI_ReturnGrowth.strict_return_ge_offset hmono k (l - k)
    _ = N l := by rw [hsum]

/-- Consecutive return times differ by at least one. -/
theorem consecutive_return_gap
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    N k + 1 ≤ N (k + 1) := by
  exact TrackD_ReturnTimes.strict_return_succ_le hmono k

end TrackAB_ReturnSeparation

/-! ## 25A. Parallel track: address tail localization -/

namespace TrackAC_AddressTailLocalization

open TrackB_PrefixAddress

/-- If two digit streams agree from `m` for `n` digits, their length-`m+n`
addresses differ exactly by their length-`m` prefixes. -/
theorem addressPartial_sub_eq_prefix_sub_of_tail_agreement
    {R : Type*} [Ring R] (beta : R) (d e : ℕ → R) (m n : ℕ)
    (htail : ∀ k < n, d (m + k) = e (m + k)) :
    addressPartial beta d (m + n) - addressPartial beta e (m + n) =
      addressPartial beta d m - addressPartial beta e m := by
  rw [addressPartial_add_length, addressPartial_add_length]
  have hEq : addressPartial beta (fun k => d (m + k)) n =
      addressPartial beta (fun k => e (m + k)) n := by
    apply addressPartial_congr
    intro k hk
    exact htail k hk
  rw [hEq]
  abel

end TrackAC_AddressTailLocalization

/-! ## 25B. Parallel track: occurrence context reconstruction -/

namespace TrackAD_OccurrenceContext

open TrackC_Occurrences

/-- An occurrence witness reconstructs the substituted word from its left context,
occurrence letter, and right context. -/
theorem occurrence_reconstruct
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left ++ [a] ++ o.right = sigma b := by
  simpa [List.append_assoc] using o.decomp.symm

/-- The occurrence letter is located immediately after its left context. -/
theorem occurrence_left_length_lt_word_length
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left.length < (sigma b).length := by
  exact TrackH_OccurrenceGeometry.occurrence_left_length_lt o

end TrackAD_OccurrenceContext

/-! ## 25C. Parallel track: return enumeration arithmetic -/

namespace TrackAE_ReturnArithmetic

/-- A strict natural return enumeration advances by at least `t` after `t` indices. -/
theorem return_offset_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k t : ℕ) :
    N k + t ≤ N (k + t) :=
  TrackI_ReturnGrowth.strict_return_ge_offset hmono k t

/-- In particular, a positive index offset gives a strict increase in time. -/
theorem return_offset_strict
    {N : ℕ → ℕ} (hmono : StrictMono N) (k t : ℕ) (ht : 0 < t) :
    N k < N (k + t) := by
  apply hmono
  omega

end TrackAE_ReturnArithmetic


/-! ## 26A. Parallel track: address cancellation consequences -/

namespace TrackAF_AddressCancellation

open TrackB_PrefixAddress

/-- Equal tails can be cancelled from equal-length finite addresses. -/
theorem addressPartial_eq_iff_prefix_eq_of_tail_agreement
    {R : Type*} [Ring R] (beta : R) (d e : ℕ → R) (m n : ℕ)
    (htail : ∀ k < n, d (m + k) = e (m + k)) :
    addressPartial beta d (m + n) = addressPartial beta e (m + n) ↔
      addressPartial beta d m = addressPartial beta e m := by
  have hdiff := TrackAC_AddressTailLocalization.addressPartial_sub_eq_prefix_sub_of_tail_agreement
    beta d e m n htail
  constructor
  · intro h
    have hz : addressPartial beta d (m + n) - addressPartial beta e (m + n) = 0 := by rw [h]; simp
    rw [hdiff] at hz
    exact sub_eq_zero.mp hz
  · intro h
    have hz : addressPartial beta d m - addressPartial beta e m = 0 := by rw [h]; simp
    rw [← hdiff] at hz
    exact sub_eq_zero.mp hz

/-! The contrapositive form is the one consumed by the Garsia route: once two
prefix addresses differ, agreeing tails cannot make a later truncation equal. -/

theorem addressPartial_ne_of_prefix_ne_of_tail_agreement
    {R : Type*} [Ring R] (beta : R) (d e : ℕ → R) (m n : ℕ)
    (htail : ∀ k < n, d (m + k) = e (m + k))
    (hpref : addressPartial beta d m ≠ addressPartial beta e m) :
    addressPartial beta d (m + n) ≠ addressPartial beta e (m + n) := by
  intro h
  apply hpref
  exact (addressPartial_eq_iff_prefix_eq_of_tail_agreement
    beta d e m n htail).mp h

end TrackAF_AddressCancellation

/-! ## 26B. Parallel track: occurrence suffix geometry -/

namespace TrackAG_OccurrenceSuffix

open TrackC_Occurrences

/-- The occurrence plus its right context is nonempty. -/
theorem occurrence_letter_right_ne_nil
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    a :: o.right ≠ [] := by
  simp

/-- Every occurrence witnesses that the substituted word itself is nonempty. -/
theorem substituted_word_ne_nil_of_occurrence
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    sigma b ≠ [] := by
  rw [o.decomp]
  simp

/-- The right context length is strictly smaller than the whole substituted word length. -/
theorem occurrence_right_length_lt_word_length
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.right.length < (sigma b).length := by
  rw [o.decomp]
  simp only [List.length_append, List.length_cons]
  omega

end TrackAG_OccurrenceSuffix

/-! ## 26C. Parallel track: return-time injectivity and bounds -/

namespace TrackAH_ReturnBounds

/-- A strict return enumeration is injective. -/
theorem returnEnumeration_injective
    {N : ℕ → ℕ} (hmono : StrictMono N) : Function.Injective N :=
  hmono.injective

/-- Every later return is at least one time unit later. -/
theorem return_time_succ_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    N k + 1 ≤ N (k + 1) :=
  TrackD_ReturnTimes.strict_return_succ_le hmono k

/-- The enumeration index is always bounded by its return time. -/
theorem return_index_le_time
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) : k ≤ N k :=
  TrackD_ReturnTimes.returnEnumeration_index_le_time hmono k

end TrackAH_ReturnBounds


/-! ## 27A. Parallel track: occurrence length arithmetic -/

namespace TrackAI_OccurrenceLength

open TrackC_Occurrences

/-- An occurrence splits the substituted-word length into left context, one letter, and right context. -/
theorem occurrence_length_eq
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    (sigma b).length = o.left.length + 1 + o.right.length := by
  rw [o.decomp]
  simp only [List.length_append, List.length_cons]
  omega

/-- Both contexts together are strictly shorter than the substituted word. -/
theorem contexts_length_lt_word
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha}
    (o : OccurrenceWitness sigma a b) :
    o.left.length + o.right.length < (sigma b).length := by
  rw [occurrence_length_eq o]
  omega

end TrackAI_OccurrenceLength

/-! ## 27B. Parallel track: return enumeration lower growth -/

namespace TrackAJ_ReturnLowerGrowth

/-- A strictly increasing natural-valued sequence dominates its initial value plus the index. -/
theorem initial_add_index_le
    {N : ℕ → ℕ} (hmono : StrictMono N) (k : ℕ) :
    N 0 + k ≤ N k := by
  simpa using TrackI_ReturnGrowth.strict_return_ge_offset hmono 0 k

/-- In particular, every strict return enumeration dominates the identity when it begins at zero. -/
theorem index_le_of_zero_start
    {N : ℕ → ℕ} (hmono : StrictMono N) (h0 : N 0 = 0) (k : ℕ) :
    k ≤ N k := by
  have h := initial_add_index_le hmono k
  simpa [h0] using h

end TrackAJ_ReturnLowerGrowth

/-! ## 27C. Parallel track: address prefix invariance -/

namespace TrackAK_AddressPrefix

open TrackB_PrefixAddress

/-- Changing digits at indices at least `n` does not affect the length-`n` address. -/
theorem addressPartial_ignores_late_digits
    {R : Type*} [Semiring R] (beta : R)
    {d e : ℕ → R} {n : ℕ}
    (h : ∀ k, k < n → d k = e k) :
    addressPartial beta d n = addressPartial beta e n := by
  exact TrackO_AddressAgreement.addressPartial_eq_of_eq_on_lt beta h

/-- If a digit stream is zero before `n`, its length-`n` address vanishes. -/
theorem addressPartial_vanishes_of_prefix_zero
    {R : Type*} [Semiring R] (beta : R)
    {d : ℕ → R} {n : ℕ}
    (h : ∀ k, k < n → d k = 0) :
    addressPartial beta d n = 0 := by
  exact TrackO_AddressAgreement.addressPartial_zero_of_vanishes beta h

end TrackAK_AddressPrefix


/-! ## 28A. Parallel track: occurrence support corollaries -/

namespace TrackAL_OccurrenceSupport

open TrackC_Occurrences

/-- Membership in a substituted word is equivalent to existence of an explicit occurrence context. -/
theorem mem_iff_nonempty_occurrenceWitness
    {alpha : Type*} {sigma : Substitution alpha} {a b : alpha} :
    a ∈ sigma b ↔ Nonempty (OccurrenceWitness sigma a b) :=
  TrackC_Occurrences.mem_iff_nonempty_occurrenceWitness

/-- For a finite alphabet, nonzero incidence is exactly support membership. -/
theorem incidence_ne_zero_iff_mem
    {alpha : Type*} [DecidableEq alpha] [Fintype alpha]
    {sigma : Substitution alpha} {a b : alpha} :
    incidenceMatrix sigma a b ≠ 0 ↔ a ∈ sigma b := by
  simpa [Nat.pos_iff_ne_zero] using
    (TrackC_Occurrences.incidence_pos_iff_mem (sigma := sigma) (a := a) (b := b))

end TrackAL_OccurrenceSupport

/-! ## 28B. Parallel track: return enumeration comparison -/

namespace TrackAM_ReturnComparison

/-- Strictly increasing return enumerations preserve disequality of indices. -/
theorem ne_of_time_ne
    {N : ℕ → ℕ} {k l : ℕ}
    (h : N k ≠ N l) : k ≠ l := by
  intro hkl
  apply h
  simp [hkl]

/-- Equality of return times is equivalent to equality of indices. -/
theorem time_eq_iff_index_eq
    {N : ℕ → ℕ} (hmono : StrictMono N) {k l : ℕ} :
    N k = N l ↔ k = l := by
  constructor
  · exact hmono.injective.eq_iff.mp
  · intro h
    simp [h]

end TrackAM_ReturnComparison

/-! ## 28C. Parallel track: address prefix extensionality -/

namespace TrackAN_AddressExtensionality

open TrackB_PrefixAddress

/-- Prefix addresses depend only on the first `n` digits. -/
theorem addressPartial_ext
    {R : Type*} [Semiring R] (beta : R)
    {d e : ℕ → R} {n : ℕ}
    (h : ∀ k < n, d k = e k) :
    addressPartial beta d n = addressPartial beta e n :=
  TrackO_AddressAgreement.addressPartial_eq_of_eq_on_lt beta h

/-- Pointwise-equal digit streams have all finite addresses equal. -/
theorem addressPartial_congr_all
    {R : Type*} [Semiring R] (beta : R)
    {d e : ℕ → R} (h : d = e) (n : ℕ) :
    addressPartial beta d n = addressPartial beta e n := by
  subst e
  rfl

end TrackAN_AddressExtensionality

end Foundations
