import Mathlib
import Foundations.WordSubstitution.FiniteSubstitution

/-!
# Adelic product and polynomial separation

Generic number-field, finite-place, polynomial, and special-cylinder estimates.
The statements are reusable arithmetic foundations; source-paper provenance is
not part of their namespace or module identity.
-/

namespace Foundations

/-! ## 12. Number-field product formula and the integral finite-place bound

This is the kernel-level arithmetic core used in the adelic Garsia separation
argument.  It deliberately works with `RingOfIntegers K`: evaluating an
integer polynomial at an algebraic integer lands there automatically, and
Mathlib's normalized finite places are at most one on every such value.
-/

section AdelicGarsia

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- Every normalized finite place is at most one on an algebraic integer. -/
theorem finitePlace_ringOfIntegers_le_one
    (w : NumberField.FinitePlace K) (x : NumberField.RingOfIntegers K) :
    w (x : K) ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq w (x : K)]
  exact NumberField.FinitePlace.norm_le_one K w.maximalIdeal x

/-- The exact normalized product formula, exposed in the form used by the source argument. -/
theorem adelic_product_formula
    {x : K} (hx : x ≠ 0) :
    (∏ w : NumberField.InfinitePlace K, w x ^ w.mult) *
        ∏ᶠ (w : NumberField.FinitePlace K), w x = 1 := by
  exact NumberField.prod_abs_eq_one hx

/-- The finite-place product of a nonzero algebraic integer is the reciprocal
of the absolute value of its integral norm. -/
theorem finitePlace_product_ringOfIntegers
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0) :
    ∏ᶠ (w : NumberField.FinitePlace K), w (x : K) =
      |(((Algebra.norm ℤ) x : ℤ) : ℝ)|⁻¹ := by
  simpa using NumberField.FinitePlace.prod_eq_inv_abs_norm_int hx

/-- A nonzero integer has real absolute value at least one, hence the
reciprocal of that absolute value is at most one. -/
theorem inv_abs_intCast_le_one {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)|⁻¹ ≤ 1 := by
  have hOne : (1 : ℝ) ≤ |(n : ℝ)| := by
    exact_mod_cast Int.one_le_abs hn
  have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  exact (inv_le_one₀ hpos).2 hOne

/-- Consequently, the complete finite-place product of a nonzero algebraic
integer is at most one.  This is the precise fact used when finite places are
omitted from the source argument's lower-bound estimate. -/
theorem finitePlace_product_ringOfIntegers_le_one
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0) :
    (∏ᶠ (w : NumberField.FinitePlace K), w (x : K)) ≤ 1 := by
  rw [finitePlace_product_ringOfIntegers hx]
  apply inv_abs_intCast_le_one
  exact (Algebra.norm_ne_zero_iff.mpr hx)

/-- Elementary extraction of a lower bound from a product formula: if
`a * b = 1`, `a` is nonnegative, and the omitted factor `b` is at most one,
then `a ≥ 1`. -/
theorem one_le_left_factor_of_mul_eq_one
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a * b = 1) :
    1 ≤ a := by
  have hmul : a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb ha
  rw [hab] at hmul
  simpa using hmul

/-- The Archimedean part of the product formula of a nonzero algebraic
integer is at least one.  This is the kernel-level Garsia separation core:
all omitted finite-place factors can only decrease the product. -/
theorem one_le_infinitePlace_product_ringOfIntegers
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0) :
    1 ≤ ∏ w : NumberField.InfinitePlace K, w (x : K) ^ w.mult := by
  apply one_le_left_factor_of_mul_eq_one
  · positivity
  · exact finitePlace_product_ringOfIntegers_le_one hx
  · exact NumberField.prod_abs_eq_one (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx)

/-- Evaluate an integer polynomial at an algebraic integer *inside* the ring
of integers.  This is the formal object corresponding to the source argument's `F(β)`
when `β` is integral. -/
def integralPolynomialValue
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K) :
    NumberField.RingOfIntegers K :=
  Polynomial.eval₂ (Int.castRingHom (NumberField.RingOfIntegers K)) β F

/-- Every finite place is bounded by one on an integer-polynomial value at an
algebraic integer.  This is the finite-place half of the Garsia argument and
requires no prime-ideal factorization. -/
theorem finitePlace_integralPolynomialValue_le_one
    (w : NumberField.FinitePlace K)
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K) :
    w ((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K) ≤ 1 := by
  exact finitePlace_ringOfIntegers_le_one w (integralPolynomialValue F β)

end AdelicGarsia

section IntegralPolynomialCast

variable {K : Type*} [Field K]

/-- If an integer-polynomial value is nonzero, its cast to the number field is
nonzero as well.  This lemma needs only the field structure, not the number-field
instance. -/
theorem coe_integralPolynomialValue_ne_zero
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K)
    (hF : integralPolynomialValue F β ≠ 0) :
    ((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K) ≠ 0 := by
  exact_mod_cast hF

end IntegralPolynomialCast

section AdelicGarsia

variable {K : Type*} [Field K] [NumberField K]

/-- Product formula specialized to a nonzero integer-polynomial value at an
algebraic integer. -/
theorem integralPolynomialValue_product_formula
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K)
    (hF : integralPolynomialValue F β ≠ 0) :
    (∏ w : NumberField.InfinitePlace K,
        w ((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K) ^ w.mult) *
      ∏ᶠ (w : NumberField.FinitePlace K),
        w ((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K) = 1 := by
  exact adelic_product_formula (coe_integralPolynomialValue_ne_zero F β hF)


/-! ### Elementary conjugate-place coefficient bounds

The next lemmas deliberately avoid number-field embeddings.  They formalize
the real inequality used at every contracting Archimedean place: a bounded
coefficient Horner expansion at a point of absolute value at most `r < 1` is
bounded uniformly by `M / (1-r)`.  Later place-specific code only has to
instantiate `r` by the absolute value of the corresponding Pisot conjugate.
-/

/-- Recursive finite geometric majorant `1 + r + ...`, written in the same
Horner recursion as a polynomial evaluation. -/
def geometricBound (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + r * geometricBound r n

theorem geometricBound_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ n, 0 ≤ geometricBound r n := by
  intro n
  induction n with
  | zero => simp [geometricBound]
  | succ n ih =>
      simp only [geometricBound]
      positivity

/-- For `0 ≤ r < 1`, every finite geometric majorant is bounded by the
infinite geometric value `(1-r)⁻¹`. -/
theorem geometricBound_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ n, geometricBound r n ≤ (1 - r)⁻¹ := by
  intro n
  induction n with
  | zero =>
      simp only [geometricBound]
      exact inv_nonneg.mpr (sub_nonneg.mpr (le_of_lt hr1))
  | succ n ih =>
      simp only [geometricBound]
      have hmul : r * geometricBound r n ≤ r * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left ih hr0
      calc
        1 + r * geometricBound r n ≤ 1 + r * (1 - r)⁻¹ := by nlinarith [hmul]
        _ = (1 - r)⁻¹ := by
          have hne : 1 - r ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
          field_simp [hne]
          ring

/-- Horner evaluation of a finite real coefficient list, constant coefficient
first. -/
def hornerEval (z : ℝ) : List ℝ → ℝ
  | [] => 0
  | a :: as => a + z * hornerEval z as

/-- A coefficientwise bound propagates through Horner evaluation with the
recursive geometric majorant. -/
theorem abs_hornerEval_le_geometricBound
    {z r M : ℝ} (hr0 : 0 ≤ r) (hz : |z| ≤ r) :
    ∀ cs : List ℝ,
      (∀ a ∈ cs, |a| ≤ M) →
      |hornerEval z cs| ≤ M * geometricBound r cs.length := by
  intro cs
  induction cs with
  | nil =>
      intro hcoeff
      simp [hornerEval, geometricBound]
  | cons a as ih =>
      intro hcoeff
      have ha : |a| ≤ M := hcoeff a (by simp)
      have has : ∀ b ∈ as, |b| ≤ M := by
        intro b hb
        exact hcoeff b (by simp [hb])
      have htail := ih has
      have hprod : |z| * |hornerEval z as| ≤ r * (M * geometricBound r as.length) := by
        exact mul_le_mul hz htail (abs_nonneg _) hr0
      calc
        |hornerEval z (a :: as)|
            = |a + z * hornerEval z as| := by rfl
        _ ≤ |a| + |z * hornerEval z as| := abs_add_le _ _
        _ = |a| + |z| * |hornerEval z as| := by rw [abs_mul]
        _ ≤ M + r * (M * geometricBound r as.length) := add_le_add ha hprod
        _ = M * geometricBound r (a :: as).length := by
          simp only [List.length_cons, geometricBound]
          ring

/-- Uniform contracting-place bound used in the Garsia argument. -/
theorem abs_hornerEval_le_inv_one_sub
    {z r M : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M) (hz : |z| ≤ r)
    (cs : List ℝ) (hcoeff : ∀ a ∈ cs, |a| ≤ M) :
    |hornerEval z cs| ≤ M * (1 - r)⁻¹ := by
  calc
    |hornerEval z cs| ≤ M * geometricBound r cs.length :=
      abs_hornerEval_le_geometricBound hr0 hz cs hcoeff
    _ ≤ M * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left (geometricBound_le_inv_one_sub hr0 hr1 cs.length) hM0


/-! ### Distinguished factor bookkeeping

The product-formula argument next isolates one Archimedean place.  These
lemmas make that finite-product bookkeeping explicit before any specialized
embedding facts are introduced.
-/

section DistinguishedFactor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite product is the distinguished factor times the product over all
remaining indices. -/
theorem prod_eq_distinguished_mul_erase
    (f : ι → ℝ) (i₀ : ι) :
    (∏ i, f i) = f i₀ * ∏ i ∈ (Finset.univ.erase i₀), f i := by
  symm
  exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)

/-- The same decomposition for normalized infinite-place factors. -/
theorem infinitePlace_product_eq_distinguished_mul_erase
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (x : K) (w₀ : NumberField.InfinitePlace K) :
    (∏ w : NumberField.InfinitePlace K, w x ^ w.mult) =
      (w₀ x ^ w₀.mult) *
        ∏ w ∈ (Finset.univ.erase w₀), w x ^ w.mult := by
  exact prod_eq_distinguished_mul_erase
    (fun w : NumberField.InfinitePlace K => w x ^ w.mult) w₀


/-- If every factor in a finite product is nonnegative and at most `C`, then
the product is at most the corresponding power of `C`. -/
theorem prod_le_pow_of_factor_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hfC : ∀ i ∈ s, f i ≤ C) :
    (∏ i ∈ s, f i) ≤ C ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 : 0 ≤ f a := hf0 a (by simp [ha])
      have haC : f a ≤ C := hfC a (by simp [ha])
      have hs0 : ∀ i ∈ s, 0 ≤ f i := by
        intro i hi
        exact hf0 i (by simp [hi])
      have hsC : ∀ i ∈ s, f i ≤ C := by
        intro i hi
        exact hfC i (by simp [hi])
      have hih := ih hs0 hsC
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      calc
        f a * ∏ x ∈ s, f x ≤ C * ∏ x ∈ s, f x :=
          mul_le_mul_of_nonneg_right haC (Finset.prod_nonneg hs0)
        _ ≤ C * C ^ s.card := mul_le_mul_of_nonneg_left hih hC
        _ = C ^ s.card * C := by ring

/-- If a nonnegative distinguished factor times a remainder is at least one,
and the remainder is at most a positive bound `B`, then the distinguished
factor is at least `B⁻¹`. -/
theorem inv_le_distinguished_of_one_le_mul_of_le
    {a b B : ℝ}
    (ha0 : 0 ≤ a)
    (hprod : 1 ≤ a * b)
    (hbB : b ≤ B)
    (hBpos : 0 < B) :
    B⁻¹ ≤ a := by
  have hAB : 1 ≤ a * B := by
    calc
      1 ≤ a * b := hprod
      _ ≤ a * B := mul_le_mul_of_nonneg_left hbB ha0
  have hdiv : 1 / B ≤ a := (div_le_iff₀ hBpos).2 (by simpa [mul_comm] using hAB)
  simpa [one_div] using hdiv

/-- A ready-to-use distinguished-factor lower bound from a product lower
bound and uniform bounds on all remaining factors. -/
theorem inv_pow_le_distinguished_of_product_ge_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i₀ : ι) {C : ℝ}
    (hCpos : 0 < C)
    (hf0 : ∀ i, 0 ≤ f i)
    (hfC : ∀ i, i ≠ i₀ → f i ≤ C)
    (hprod : 1 ≤ ∏ i, f i) :
    (C ^ (Finset.univ.erase i₀).card)⁻¹ ≤ f i₀ := by
  let s := Finset.univ.erase i₀
  have hsprod : (∏ i, f i) = f i₀ * ∏ i ∈ s, f i := by
    simpa [s] using prod_eq_distinguished_mul_erase f i₀
  have hrem : (∏ i ∈ s, f i) ≤ C ^ s.card := by
    apply prod_le_pow_of_factor_le s f (le_of_lt hCpos)
    · intro i hi
      exact hf0 i
    · intro i hi
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      exact hfC i hne
  have hpowpos : 0 < C ^ s.card := pow_pos hCpos _
  apply inv_le_distinguished_of_one_le_mul_of_le (hf0 i₀)
  · rw [← hsprod]
    exact hprod
  · exact hrem
  · exact hpowpos


/-- Product-formula separation at one distinguished infinite place for a
nonzero algebraic integer.  If all other normalized infinite-place factors
are bounded by `C`, then the distinguished factor is bounded below by the
reciprocal power dictated by the number of remaining places. -/
theorem infinitePlace_distinguished_lower_bound_ringOfIntegers
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) {C : ℝ}
    (hCpos : 0 < C)
    (hbound : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ →
      w (x : K) ^ w.mult ≤ C) :
    (C ^ (Finset.univ.erase w₀).card)⁻¹ ≤
      w₀ (x : K) ^ w₀.mult := by
  apply inv_pow_le_distinguished_of_product_ge_one
    (fun w : NumberField.InfinitePlace K => w (x : K) ^ w.mult) w₀ hCpos
  · intro w
    exact pow_nonneg (apply_nonneg w (x : K)) _
  · intro w hw
    exact hbound w hw
  · exact one_le_infinitePlace_product_ringOfIntegers hx


/-! ### Multiplicity-weighted distinguished-place separation

The normalized infinite-place product uses multiplicity `1` at real places
and `2` at complex places.  The next lemmas therefore sharpen the coarse
cardinality exponent to the exact sum of multiplicities over the remaining
places.
-/

/-- Monotonicity of natural powers for nonnegative real bases. -/
theorem natPow_le_natPow_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        a ^ n * a ≤ b ^ n * a := mul_le_mul_of_nonneg_right ih ha
        _ ≤ b ^ n * b :=
          mul_le_mul_of_nonneg_left hab (pow_nonneg (le_trans ha hab) _)

/-- A multiplicity-weighted finite product is bounded by the corresponding
power whose exponent is the sum of the multiplicities. -/
theorem prod_pow_le_pow_sum_of_factor_le
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (m : ι → ℕ) {C : ℝ}
    (hC : 0 ≤ C)
    (hf0 : ∀ i ∈ s, 0 ≤ f i)
    (hfC : ∀ i ∈ s, f i ≤ C) :
    (∏ i ∈ s, f i ^ m i) ≤ C ^ (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 : 0 ≤ f a := hf0 a (by simp [ha])
      have haC : f a ≤ C := hfC a (by simp [ha])
      have hs0 : ∀ i ∈ s, 0 ≤ f i := by
        intro i hi
        exact hf0 i (by simp [hi])
      have hsC : ∀ i ∈ s, f i ≤ C := by
        intro i hi
        exact hfC i (by simp [hi])
      have hih := ih hs0 hsC
      have hapow : f a ^ m a ≤ C ^ m a :=
        natPow_le_natPow_of_nonneg ha0 haC (m a)
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      calc
        f a ^ m a * ∏ x ∈ s, f x ^ m x
            ≤ C ^ m a * ∏ x ∈ s, f x ^ m x :=
              mul_le_mul_of_nonneg_right hapow
                (Finset.prod_nonneg (by
                  intro i hi
                  exact pow_nonneg (hs0 i hi) _))
        _ ≤ C ^ m a * C ^ (∑ x ∈ s, m x) :=
              mul_le_mul_of_nonneg_left hih (pow_nonneg hC _)

/-- Exact multiplicity-weighted product-formula separation at one infinite
place.  A common bound `C` on the *unnormalized* remaining place values gives
an exponent equal to the sum of their real/complex multiplicities. -/
theorem infinitePlace_distinguished_lower_bound_weighted
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) {C : ℝ}
    (hCpos : 0 < C)
    (hbound : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ → w (x : K) ≤ C) :
    (C ^ (∑ w ∈ (Finset.univ.erase w₀), w.mult))⁻¹ ≤
      w₀ (x : K) ^ w₀.mult := by
  let s := Finset.univ.erase w₀
  have hsprod :
      (∏ w : NumberField.InfinitePlace K, w (x : K) ^ w.mult) =
        (w₀ (x : K) ^ w₀.mult) * ∏ w ∈ s, w (x : K) ^ w.mult := by
    simpa [s] using infinitePlace_product_eq_distinguished_mul_erase (x : K) w₀
  have hrem :
      (∏ w ∈ s, w (x : K) ^ w.mult) ≤
        C ^ (∑ w ∈ s, w.mult) := by
    apply prod_pow_le_pow_sum_of_factor_le s
      (fun w : NumberField.InfinitePlace K => w (x : K))
      (fun w => w.mult) (le_of_lt hCpos)
    · intro w hw
      exact apply_nonneg w (x : K)
    · intro w hw
      exact hbound w (Finset.mem_erase.mp hw).1
  have hpowpos : 0 < C ^ (∑ w ∈ s, w.mult) := pow_pos hCpos _
  apply inv_le_distinguished_of_one_le_mul_of_le
      (pow_nonneg (apply_nonneg w₀ (x : K)) _)
  · rw [← hsprod]
    exact one_le_infinitePlace_product_ringOfIntegers hx
  · exact hrem
  · exact hpowpos

/-- At a real distinguished place the multiplicity is one, so the preceding
bound is directly a lower bound on the place value itself. -/
theorem infinitePlace_real_distinguished_lower_bound_weighted
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal) {C : ℝ}
    (hCpos : 0 < C)
    (hbound : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ → w (x : K) ≤ C) :
    (C ^ (∑ w ∈ (Finset.univ.erase w₀), w.mult))⁻¹ ≤ w₀ (x : K) := by
  have h := infinitePlace_distinguished_lower_bound_weighted hx w₀ hCpos hbound
  simpa [NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀⟩] using h


/-! ### Exact degree bookkeeping and evaluation through infinite embeddings -/

/-- Removing a real distinguished infinite place removes exactly one from the
sum of infinite-place multiplicities. -/
theorem sum_mult_erase_real_eq_finrank_sub_one
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal) :
    (∑ w ∈ (Finset.univ.erase w₀), w.mult) = Module.finrank ℚ K - 1 := by
  have htotal : (∑ w : NumberField.InfinitePlace K, w.mult) = Module.finrank ℚ K :=
    NumberField.InfinitePlace.sum_mult_eq
  have herase :
      (∑ w ∈ (Finset.univ.erase w₀), w.mult) + w₀.mult =
        ∑ w : NumberField.InfinitePlace K, w.mult := by
    simpa [add_comm] using
      (Finset.sum_erase_add (s := (Finset.univ : Finset (NumberField.InfinitePlace K)))
        (f := fun w : NumberField.InfinitePlace K => w.mult) (Finset.mem_univ w₀))
  rw [NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀⟩] at herase
  omega

/-- Integer-polynomial evaluation commutes with the complex embedding attached
 to an infinite place.  This is the exact bridge from `F(β)` in the ring of
 integers to evaluation at the conjugate `w.embedding β`. -/
theorem embedding_integralPolynomialValue
    {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K) :
    w.embedding (((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K)) =
      Polynomial.eval₂ (Int.castRingHom ℂ)
        (w.embedding ((β : NumberField.RingOfIntegers K) : K)) F := by
  simp [integralPolynomialValue]

/-! A nonzero value at one infinite embedding certifies nonvanishing in the
ring of integers.  This is the direction needed to discharge Garsia's `hF`
from a concrete distinguished-place address calculation. -/
theorem integralPolynomialValue_ne_zero_of_infinitePlace_eval_ne_zero
    {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K)
    (heval : Polynomial.eval₂ (Int.castRingHom ℂ)
        (w.embedding ((β : NumberField.RingOfIntegers K) : K)) F ≠ 0) :
    integralPolynomialValue F β ≠ 0 := by
  intro hzero
  apply heval
  rw [← embedding_integralPolynomialValue w F β, hzero]
  simp

/-- Consequently the value of an infinite place on `F(β)` is exactly the
 complex norm of the polynomial evaluated at the corresponding conjugate. -/
theorem infinitePlace_integralPolynomialValue_eq_norm_eval
    {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K) :
    w (((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K)) =
      ‖Polynomial.eval₂ (Int.castRingHom ℂ)
        (w.embedding ((β : NumberField.RingOfIntegers K) : K)) F‖ := by
  rw [← NumberField.InfinitePlace.norm_embedding_eq w]
  rw [embedding_integralPolynomialValue w F β]

/-- Real Perron place version of the weighted separation theorem with the
 exponent simplified to `[K:ℚ]-1`. -/
theorem infinitePlace_real_distinguished_lower_bound_degree
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    {x : NumberField.RingOfIntegers K} (hx : x ≠ 0)
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal) {C : ℝ}
    (hCpos : 0 < C)
    (hbound : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ → w (x : K) ≤ C) :
    (C ^ (Module.finrank ℚ K - 1))⁻¹ ≤ w₀ (x : K) := by
  have h := infinitePlace_real_distinguished_lower_bound_weighted hx w₀ hw₀ hCpos hbound
  rw [sum_mult_erase_real_eq_finrank_sub_one w₀ hw₀] at h
  exact h


/-! ### Complex Horner bounds and polynomial-value separation -/

/-- Horner evaluation for complex coefficients, ordered from constant term
upwards.  This mirrors the real-valued helper above but is the version needed
at non-real infinite places. -/
def hornerEvalComplex (z : ℂ) : List ℂ → ℂ
  | [] => 0
  | a :: as => a + z * hornerEvalComplex z as

/-- A complex Horner expression is bounded by the same finite geometric
majorant used in the real case. -/
theorem norm_hornerEvalComplex_le_geometricBound
    {z : ℂ} {r M : ℝ}
    (hr0 : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ∀ cs : List ℂ,
      (∀ a ∈ cs, ‖a‖ ≤ M) →
      ‖hornerEvalComplex z cs‖ ≤ M * geometricBound r cs.length := by
  intro cs
  induction cs with
  | nil =>
      intro hcoeff
      simp [hornerEvalComplex, geometricBound]
  | cons a as ih =>
      intro hcoeff
      have ha : ‖a‖ ≤ M := hcoeff a (by simp)
      have has : ∀ b ∈ as, ‖b‖ ≤ M := by
        intro b hb
        exact hcoeff b (by simp [hb])
      have hih := ih has
      have hprod : ‖z‖ * ‖hornerEvalComplex z as‖ ≤
          r * (M * geometricBound r as.length) := by
        exact mul_le_mul hz hih (norm_nonneg _) hr0
      calc
        ‖hornerEvalComplex z (a :: as)‖
            = ‖a + z * hornerEvalComplex z as‖ := by rfl
        _ ≤ ‖a‖ + ‖z * hornerEvalComplex z as‖ := norm_add_le _ _
        _ = ‖a‖ + ‖z‖ * ‖hornerEvalComplex z as‖ := by rw [norm_mul]
        _ ≤ M + r * (M * geometricBound r as.length) := add_le_add ha hprod
        _ = M * geometricBound r (a :: as).length := by
          simp only [List.length_cons, geometricBound]
          ring

/-- Infinite complex Horner tails satisfy the usual `M/(1-r)` bound when the
argument lies in a disk of radius `r < 1`. -/
theorem norm_hornerEvalComplex_le_inv_one_sub
    {z : ℂ} {r M : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M)
    (hz : ‖z‖ ≤ r)
    (cs : List ℂ)
    (hcoeff : ∀ a ∈ cs, ‖a‖ ≤ M) :
    ‖hornerEvalComplex z cs‖ ≤ M * (1 - r)⁻¹ := by
  have hfinite :
      ‖hornerEvalComplex z cs‖ ≤ M * geometricBound r cs.length :=
    norm_hornerEvalComplex_le_geometricBound hr0 hz cs hcoeff
  have hgeom :
      M * geometricBound r cs.length ≤ M * (1 - r)⁻¹ :=
    mul_le_mul_of_nonneg_left (geometricBound_le_inv_one_sub hr0 hr1 cs.length) hM0
  exact hfinite.trans hgeom

/-- Garsia separation specialized to an integer-polynomial value.  Once every
non-Perron conjugate evaluation has been bounded by `C`, the global product
formula yields the degree-`[K:ℚ]-1` lower bound at the real Perron place. -/
theorem integralPolynomialValue_real_place_lower_bound_of_conjugates
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (F : Polynomial ℤ) (β : NumberField.RingOfIntegers K)
    (hFβ : integralPolynomialValue F β ≠ 0)
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal)
    {C : ℝ} (hCpos : 0 < C)
    (hconj : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ →
      ‖Polynomial.eval₂ (Int.castRingHom ℂ)
        (w.embedding ((β : NumberField.RingOfIntegers K) : K)) F‖ ≤ C) :
    (C ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      w₀ (((integralPolynomialValue F β : NumberField.RingOfIntegers K) : K)) := by
  apply infinitePlace_real_distinguished_lower_bound_degree hFβ w₀ hw₀ hCpos
  intro w hw
  rw [infinitePlace_integralPolynomialValue_eq_norm_eval w F β]
  exact hconj w hw


/-! ### Integer coefficient lists and the explicit Garsia bound -/

/-- The polynomial with coefficient list ordered from constant coefficient
upwards.  This representation matches the finite coefficient strings used in
the source argument's separation argument. -/
noncomputable def polynomialOfCoeffList : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * polynomialOfCoeffList as

/-! A finite address evaluator using the same constant-to-leading list order
as `polynomialOfCoeffList`. -/

def coeffListAddress (beta : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + beta * coeffListAddress beta as

theorem coeffListAddress_append_singleton
    (beta : ℝ) (cs : List ℤ) (a : ℤ) :
    coeffListAddress beta (cs ++ [a]) =
      coeffListAddress beta cs + beta ^ cs.length * (a : ℝ) := by
  induction cs with
  | nil => simp [coeffListAddress]
  | cons b bs ih =>
      simp only [List.cons_append, coeffListAddress, List.length_cons]
      rw [ih, pow_succ]
      ring

theorem coeffListAddress_eq_polynomial_eval
    (beta : ℝ) (cs : List ℤ) :
    coeffListAddress beta cs =
      Polynomial.eval₂ (Int.castRingHom ℝ) beta
        (polynomialOfCoeffList cs) := by
  induction cs with
  | nil => simp [coeffListAddress, polynomialOfCoeffList]
  | cons a as ih =>
      simp only [coeffListAddress, polynomialOfCoeffList,
        Polynomial.eval₂_add, Polynomial.eval₂_C,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, ih]
      change (a : ℝ) + beta *
          Polynomial.eval₂ (Int.castRingHom ℝ) beta
            (polynomialOfCoeffList as) =
        (a : ℝ) + beta *
          Polynomial.eval₂ (Int.castRingHom ℝ) beta
            (polynomialOfCoeffList as)
      rfl

/-- Evaluation of `polynomialOfCoeffList` agrees exactly with complex Horner
evaluation of the cast coefficient list. -/
theorem eval₂_polynomialOfCoeffList
    (z : ℂ) (cs : List ℤ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) z (polynomialOfCoeffList cs) =
      hornerEvalComplex z (cs.map (fun a : ℤ => (a : ℂ))) := by
  induction cs with
  | nil =>
      simp [polynomialOfCoeffList, hornerEvalComplex]
  | cons a as ih =>
      simp only [polynomialOfCoeffList, Polynomial.eval₂_add, Polynomial.eval₂_C,
        Polynomial.eval₂_mul, Polynomial.eval₂_X, ih]
      simp [hornerEvalComplex]

/-- A real absolute-value coefficient bound transports to the complex norm
bound on the cast coefficient list. -/
theorem complex_coeffList_bound_of_abs
    {cs : List ℤ} {M : ℝ}
    (hcoeff : ∀ a ∈ cs, |(a : ℝ)| ≤ M) :
    ∀ c ∈ cs.map (fun a : ℤ => (a : ℂ)), ‖c‖ ≤ M := by
  induction cs with
  | nil =>
      intro c hc
      simp at hc
  | cons a as ih =>
      intro c hc
      simp only [List.map_cons, List.mem_cons] at hc
      rcases hc with hca | hc
      · subst c
        simpa using hcoeff a (by simp)
      · apply ih (fun b hb => hcoeff b (by simp [hb])) c hc

/-- Explicit contracting-disk estimate for the polynomial represented by an
integer coefficient list. -/
theorem norm_eval₂_polynomialOfCoeffList_le_inv_one_sub
    {z : ℂ} {r M : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM0 : 0 ≤ M)
    (hz : ‖z‖ ≤ r)
    (cs : List ℤ)
    (hcoeff : ∀ a ∈ cs, |(a : ℝ)| ≤ M) :
    ‖Polynomial.eval₂ (Int.castRingHom ℂ) z (polynomialOfCoeffList cs)‖ ≤
      M * (1 - r)⁻¹ := by
  rw [eval₂_polynomialOfCoeffList]
  exact norm_hornerEvalComplex_le_inv_one_sub hr0 hr1 hM0 hz
    (cs.map (fun a : ℤ => (a : ℂ))) (complex_coeffList_bound_of_abs hcoeff)

/-- Explicit Garsia separation for an integer coefficient list evaluated at a
contracting-algebraic algebraic integer.  Every non-distinguished infinite embedding is
assumed to lie in the closed disk of radius `r < 1`; then a coefficient bound
`M` gives the concrete separation constant
`(M * (1-r)⁻¹)^(-([K:ℚ]-1))` at the distinguished real place. -/
theorem coeffList_garsia_real_place_lower_bound
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (cs : List ℤ) (β : NumberField.RingOfIntegers K)
    (hval : integralPolynomialValue (polynomialOfCoeffList cs) β ≠ 0)
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal)
    {r M : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hMpos : 0 < M)
    (hcoeff : ∀ a ∈ cs, |(a : ℝ)| ≤ M)
    (hcontract : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ →
      ‖w.embedding ((β : NumberField.RingOfIntegers K) : K)‖ ≤ r) :
    ((M * (1 - r)⁻¹) ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      w₀ (((integralPolynomialValue (polynomialOfCoeffList cs) β :
        NumberField.RingOfIntegers K) : K)) := by
  have hone : 0 < 1 - r := sub_pos.mpr hr1
  have hCpos : 0 < M * (1 - r)⁻¹ :=
    mul_pos hMpos (inv_pos.mpr hone)
  apply integralPolynomialValue_real_place_lower_bound_of_conjugates
    (F := polynomialOfCoeffList cs) (β := β) hval w₀ hw₀ hCpos
  intro w hw
  exact norm_eval₂_polynomialOfCoeffList_le_inv_one_sub
    hr0 hr1 hMpos.le (hcontract w hw) cs hcoeff

/-! The same lower bound with nonvanishing discharged from the distinguished
infinite-place evaluation itself. -/

theorem coeffList_garsia_real_place_lower_bound_of_eval_ne_zero
    {K : Type*} [Field K] [NumberField K]
    [DecidableEq (NumberField.InfinitePlace K)]
    (cs : List ℤ) (β : NumberField.RingOfIntegers K)
    (w₀ : NumberField.InfinitePlace K) (hw₀ : w₀.IsReal)
    {r M : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hMpos : 0 < M)
    (hcoeff : ∀ a ∈ cs, |(a : ℝ)| ≤ M)
    (hcontract : ∀ w : NumberField.InfinitePlace K, w ≠ w₀ →
      ‖w.embedding ((β : NumberField.RingOfIntegers K) : K)‖ ≤ r)
    (heval : Polynomial.eval₂ (Int.castRingHom ℂ)
      (w₀.embedding ((β : NumberField.RingOfIntegers K) : K))
      (polynomialOfCoeffList cs) ≠ 0) :
    ((M * (1 - r)⁻¹) ^ (Module.finrank ℚ K - 1))⁻¹ ≤
      w₀ (((integralPolynomialValue (polynomialOfCoeffList cs) β :
        NumberField.RingOfIntegers K) : K)) := by
  apply coeffList_garsia_real_place_lower_bound cs β
    (integralPolynomialValue_ne_zero_of_infinitePlace_eval_ne_zero
      w₀ (polynomialOfCoeffList cs) β heval)
  exact hw₀
  all_goals assumption


/-! ### Elementary special-cylinder tail bounds -/

/-- The universal finite-place bracket used by the special-cylinder argument
already contracts at the minimal exponent `ℓ = 3`. -/
theorem finite_tail_bracket_at_three :
    2 * ((1 / 2 : ℝ) ^ (3 : ℕ)) + (1 / 2 : ℝ) < 1 := by
  norm_num

/-- A convenient algebraic form of the strict-bracket implication.  Once the
Archimedean bracket is below one, multiplying by a nonnegative leading factor
strictly improves the corresponding non-strict bound whenever that factor is
positive. -/
theorem mul_lt_of_bracket_lt_one
    {A B : ℝ} (hA : 0 < A) (hB1 : B < 1) :
    A * B < A := by
  nlinarith [mul_lt_mul_of_pos_left hB1 hA]

/-- Product aggregation for a family of strict tail brackets. -/
theorem prod_lt_one_of_nonneg_of_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (f : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i < 1) :
    ∏ i, f i < 1 := by
  rcases (inferInstance : Nonempty ι) with ⟨i₀⟩
  have hi₀ : i₀ ∈ (Finset.univ : Finset ι) := Finset.mem_univ i₀
  have hrest0 : 0 ≤ ∏ i ∈ (Finset.univ.erase i₀), f i :=
    Finset.prod_nonneg (fun i hi => hf0 i)
  have hrest1 : ∏ i ∈ (Finset.univ.erase i₀), f i ≤ 1 := by
    induction (Finset.univ.erase i₀) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hsa0 : 0 ≤ ∏ i ∈ s, f i :=
          Finset.prod_nonneg (fun i hi => hf0 i)
        calc
          f a * (∏ i ∈ s, f i) ≤ 1 * (∏ i ∈ s, f i) :=
            mul_le_mul_of_nonneg_right (le_of_lt (hf1 a)) hsa0
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 1 := by norm_num
  rw [← Finset.prod_erase_mul _ _ hi₀]
  have hmul : f i₀ * (∏ i ∈ (Finset.univ.erase i₀), f i) < 1 := by
    calc
      f i₀ * (∏ i ∈ (Finset.univ.erase i₀), f i)
          ≤ f i₀ * 1 := mul_le_mul_of_nonneg_left hrest1 (hf0 i₀)
      _ < 1 := by simpa using hf1 i₀
  simpa [mul_comm] using hmul

/-- If an Archimedean contribution is already strictly below one and a
finite-place contribution lies between zero and one, their combined tail
factor is still strictly below one. -/
theorem mul_lt_one_of_arch_lt_one_finite_le_one
    {A F : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1)
    (_hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    A * F < 1 := by
  have hAF : A * F ≤ A := by
    simpa using (mul_le_mul_of_nonneg_left hF1 hA0)
  exact lt_of_le_of_lt hAF hA1

/-- A finite product of nonnegative factors bounded by one is itself bounded
by one. -/
theorem prod_le_one_of_nonneg_of_le_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) :
    ∏ i, f i ≤ 1 := by
  have hfin : ∀ s : Finset ι, ∏ i ∈ s, f i ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hsa0 : 0 ≤ ∏ i ∈ s, f i :=
          Finset.prod_nonneg (fun i hi => hf0 i)
        have hmul : f a * (∏ i ∈ s, f i) ≤ 1 * 1 :=
          mul_le_mul (hf1 a) ih hsa0 (by norm_num)
        simpa using hmul
  simpa using hfin Finset.univ

/-- Combined Archimedean/finite-place special-cylinder product inequality.
The Archimedean family is nonempty and every one of its factors is strictly
contracting; finite-place factors need only be nonnegative and at most one. -/
theorem specialCylinder_combined_product_lt_one
    {ιA ιF : Type*} [Fintype ιA] [DecidableEq ιA] [Nonempty ιA]
    [Fintype ιF] [DecidableEq ιF]
    (arch : ιA → ℝ) (fin : ιF → ℝ)
    (harch0 : ∀ i, 0 ≤ arch i) (harch1 : ∀ i, arch i < 1)
    (hfin0 : ∀ i, 0 ≤ fin i) (hfin1 : ∀ i, fin i ≤ 1) :
    (∏ i, arch i) * (∏ j, fin j) < 1 := by
  have hA1 : (∏ i, arch i) < 1 :=
    prod_lt_one_of_nonneg_of_lt_one arch harch0 harch1
  have hA0 : 0 ≤ (∏ i, arch i) := by
    exact Finset.prod_nonneg (fun i hi => harch0 i)
  have hF1 : (∏ j, fin j) ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one fin hfin0 hfin1
  have hF0 : 0 ≤ (∏ j, fin j) := by
    exact Finset.prod_nonneg (fun j hj => hfin0 j)
  exact mul_lt_one_of_arch_lt_one_finite_le_one hA0 hA1 hF0 hF1

/-- Abstract contradiction form used when a Garsia separation lower bound
and a special-cylinder tail upper bound have the same positive leading
constant. -/
theorem separation_tail_contradiction
    {G x T : ℝ} (hG : 0 < G) (hlower : G ≤ x)
    (hupper : x ≤ G * T) (hT : T < 1) : False := by
  have hGT : G * T < G := by
    nlinarith [mul_lt_mul_of_pos_left hT hG]
  have hxG : x < G := lt_of_le_of_lt hupper hGT
  exact (not_lt_of_ge hlower) hxG

/-- Direct contradiction package for the product of Archimedean and finite
special-cylinder tail factors. -/
theorem garsia_contradiction_of_specialCylinder_product
    {ιA ιF : Type*} [Fintype ιA] [DecidableEq ιA] [Nonempty ιA]
    [Fintype ιF] [DecidableEq ιF]
    {G x : ℝ} (arch : ιA → ℝ) (fin : ιF → ℝ)
    (hG : 0 < G) (hlower : G ≤ x)
    (hupper : x ≤ G * ((∏ i, arch i) * (∏ j, fin j)))
    (harch0 : ∀ i, 0 ≤ arch i) (harch1 : ∀ i, arch i < 1)
    (hfin0 : ∀ i, 0 ≤ fin i) (hfin1 : ∀ i, fin i ≤ 1) : False := by
  apply separation_tail_contradiction hG hlower hupper
  exact specialCylinder_combined_product_lt_one arch fin harch0 harch1 hfin0 hfin1

/-- The universal finite-place bracket remains strictly below one for every
exponent at least three. -/
theorem finite_tail_bracket_of_three_le
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    2 * ((1 / 2 : ℝ) ^ ℓ) + (1 / 2 : ℝ) < 1 := by
  have hpow : ((1 / 2 : ℝ) ^ ℓ) ≤ ((1 / 2 : ℝ) ^ (3 : ℕ)) := by
    exact (pow_le_pow_iff_right_of_lt_one₀
      (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).2 hℓ
  have hthree := finite_tail_bracket_at_three
  nlinarith

/-- For every contracting ratio `0 ≤ r < 1` and every positive threshold,
there is an exponent after which all powers lie below that threshold. -/
theorem exists_pow_lt_of_contracting
    {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, r ^ n < ε := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  rw [tendsto_atTop_nhds] at ht
  obtain ⟨N, hN⟩ := ht (Set.Iio ε) hε (isOpen_Iio)
  refine ⟨N, ?_⟩
  intro n hn
  exact hN n hn

theorem exists_pow_mul_lt_of_contracting
    {q B ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hB0 : 0 ≤ B) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, q ^ n * B < ε := by
  by_cases hB : B = 0
  · refine ⟨0, ?_⟩
    intro n _
    simp [hB, hε]
  · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_contracting hq0 hq1
      (div_pos hε hBpos)
    refine ⟨N, ?_⟩
    intro n hn
    have hmul := mul_lt_mul_of_pos_right (hN n hn) hBpos
    calc
      q ^ n * B < (ε / B) * B := hmul
      _ = ε := by field_simp

/-- A finite family of contracting ratios has one common cutoff exponent. -/
theorem exists_common_pow_lt_of_finite_contracting
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (ε : ι → ℝ)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (hε : ∀ i, 0 < ε i) :
    ∃ N : ℕ, ∀ i, ∀ n ≥ N, r i ^ n < ε i := by
  choose N hN using fun i => exists_pow_lt_of_contracting (hr0 i) (hr1 i) (hε i)
  let Nmax : ℕ := Finset.univ.sup N
  refine ⟨Nmax, ?_⟩
  intro i n hn
  apply hN i n
  exact le_trans (Finset.le_sup (s := Finset.univ) (f := N) (Finset.mem_univ i)) hn


/-- The exact uniform Archimedean special-cylinder bracket used by the
project certificate for the source argument equations (16) and (18).  Here `rho` bounds
all non-Perron conjugate moduli, `Bsec` bounds the secondary prefix tail,
`Crecip = M / (1 - beta⁻¹)`, and `m = [K:ℚ]-1` is the total secondary
Archimedean multiplicity. -/
noncomputable def specialCylinderArchBracket
    (rho Bsec Crecip : ℝ) (m ell : ℕ) : ℝ :=
  2 * rho ^ ell * Bsec * Crecip ^ m + rho

/-- The universal finite-place bracket used by equations (17) and (19). -/
noncomputable def specialCylinderFiniteBracket (ell : ℕ) : ℝ :=
  2 * ((1 / 2 : ℝ) ^ ell) + (1 / 2 : ℝ)

/-- The finite special-cylinder bracket is strictly contracting for every
`ell ≥ 3`. -/
theorem specialCylinderFiniteBracket_lt_one
    {ell : ℕ} (hell : 3 ≤ ell) :
    specialCylinderFiniteBracket ell < 1 := by
  exact finite_tail_bracket_of_three_le hell

/-- For a contracting secondary radius, the exact Archimedean bracket becomes
strictly smaller than one for all sufficiently large exponents.  This is the
formal content of the Archimedean clause in the source argument Definition 8 after the
project's uniform secondary-cycle bound has been substituted. -/
theorem exists_specialCylinderArchBracket_lt_one
    {rho Bsec Crecip : ℝ} {m : ℕ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hB0 : 0 ≤ Bsec) (hC0 : 0 ≤ Crecip) :
    ∃ N : ℕ, ∀ ell ≥ N,
      specialCylinderArchBracket rho Bsec Crecip m ell < 1 := by
  let S : ℝ := Bsec * Crecip ^ m
  have hS0 : 0 ≤ S := by
    dsimp [S]
    exact mul_nonneg hB0 (pow_nonneg hC0 m)
  by_cases hS : S = 0
  · refine ⟨0, ?_⟩
    intro ell _hell
    have hprod : Bsec * Crecip ^ m = 0 := by
      simpa [S] using hS
    unfold specialCylinderArchBracket
    have hzero : 2 * rho ^ ell * Bsec * Crecip ^ m = 0 := by
      calc
        2 * rho ^ ell * Bsec * Crecip ^ m
            = (2 * rho ^ ell) * (Bsec * Crecip ^ m) := by ring
        _ = 0 := by rw [hprod, mul_zero]
    rw [hzero, zero_add]
    exact hrho1
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    have hgap : 0 < 1 - rho := sub_pos.mpr hrho1
    have heps : 0 < (1 - rho) / (2 * S) := by
      exact div_pos hgap (mul_pos (by norm_num) hSpos)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_contracting hrho0 hrho1 heps
    refine ⟨N, ?_⟩
    intro ell hell
    have hp := hN ell hell
    have hden : 0 < 2 * S := mul_pos (by norm_num) hSpos
    have hmul : 2 * S * rho ^ ell < 1 - rho := by
      calc
        2 * S * rho ^ ell < 2 * S * ((1 - rho) / (2 * S)) :=
          mul_lt_mul_of_pos_left hp hden
        _ = 1 - rho := by
          field_simp [ne_of_gt hden]
    dsimp [specialCylinderArchBracket, S] at *
    nlinarith

/-- One exponent can satisfy both the Archimedean and all finite-place
special-cylinder clauses: take the maximum of the Archimedean cutoff and 3. -/
theorem exists_common_specialCylinder_exponent
    {rho Bsec Crecip : ℝ} {m : ℕ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hB0 : 0 ≤ Bsec) (hC0 : 0 ≤ Crecip) :
    ∃ ell : ℕ, 3 ≤ ell ∧
      specialCylinderArchBracket rho Bsec Crecip m ell < 1 ∧
      specialCylinderFiniteBracket ell < 1 := by
  obtain ⟨N, hN⟩ :=
    exists_specialCylinderArchBracket_lt_one hrho0 hrho1 hB0 hC0
  let ell := max N 3
  have hNell : N ≤ ell := le_max_left _ _
  have h3ell : 3 ≤ ell := le_max_right _ _
  refine ⟨ell, h3ell, hN ell hNell, ?_⟩
  exact specialCylinderFiniteBracket_lt_one h3ell

/-- Convert the common exponent `ell` into the source argument's cylinder length
`L = ell + n - 3`. -/
theorem exists_specialCylinder_length
    {rho Bsec Crecip : ℝ} {m n : ℕ}
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 1)
    (hB0 : 0 ≤ Bsec) (hC0 : 0 ≤ Crecip) :
    ∃ L ell : ℕ, ell = L - n + 3 ∧ 3 ≤ ell ∧
      specialCylinderArchBracket rho Bsec Crecip m ell < 1 ∧
      specialCylinderFiniteBracket ell < 1 := by
  obtain ⟨ell, hell3, harch, hfin⟩ :=
    exists_common_specialCylinder_exponent hrho0 hrho1 hB0 hC0
  let L := ell + n - 3
  have hcalc : ell = L - n + 3 := by
    dsimp [L]
    omega
  exact ⟨L, ell, hcalc, hell3, harch, hfin⟩

end DistinguishedFactor

end AdelicGarsia

end Foundations
