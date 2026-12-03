import Foundations.Substitutions.Dynamics.SourceChoiceInventory
import Foundations.AdelicPowerBasis

/-!
# Explicit algebraic overlap carrier

Integral power-basis coordinates, including irrational beta and nonunits.
All conjugate coordinates are evaluated, rather than assuming a coordinate
map is injective or postulating an unspecified finite carrier.

The inverse Vandermonde gives an explicit coefficient bound. Each child
retains its exact prefix digit; multiplication by beta is the monic companion
action. No inverse powers of beta or source-dependent normalization are used.
-/

namespace PisotSpec.AlgebraicOverlapCarrier

open Classical
open Foundations.FiniteAdelicCarrier.Executable
noncomputable section

variable {d n : ℕ}

/-- A finite indexed view used to enumerate integral coefficients. Arithmetic
is performed by the existing `ExactPowerBasisRing` / `QCoordinateState` API. -/
abbrev ZCoord (d : ℕ) := Fin d → ℤ

abbrev nativeRing (a : ZCoord d) : ExactPowerBasisRing := ⟨d, List.ofFn a⟩
def nativeState (z : ZCoord d) : QCoordinateState d := rationalizeZVector d (List.ofFn z)

@[simp] theorem zcoeff_ofFn (z : ZCoord d) (i : ℕ) (hi : i < d) :
    zcoeff (List.ofFn z) i = z ⟨i, hi⟩ := by
  simp [zcoeff, List.getD_eq_getElem, hi]

@[simp] theorem nativeState_apply (z : ZCoord d) (i : Fin d) : nativeState z i = (z i : ℚ) := by
  simp [nativeState, rationalizeZVector]

def value (z : ZCoord d) (t : ℂ) : ℂ := ∑ j, (z j : ℂ) * t ^ j.val
def realValue (z : ZCoord d) (t : ℝ) : ℝ := ∑ j, (z j : ℝ) * t ^ j.val

theorem value_real (z : ZCoord d) (t : ℝ) : value z (t : ℂ) = (realValue z t : ℂ) := by
  simp [value, realValue]

theorem value_add (z w : ZCoord d) (t : ℂ) : value (z + w) t = value z t + value w t := by
  simp [value, add_mul, Finset.sum_add_distrib]

theorem value_sub (z w : ZCoord d) (t : ℂ) : value (z - w) t = value z t - value w t := by
  simp [value, sub_mul, Finset.sum_sub_distrib]

theorem value_smul (k : ℤ) (z : ZCoord d) (t : ℂ) : value (k • z) t = (k : ℂ) * value z t := by
  simp only [value, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem value_sum {A : Type*} (s : Finset A) (f : A → ZCoord d) (t : ℂ) :
    value (∑ a ∈ s, f a) t = ∑ a ∈ s, value (f a) t := by
  simp only [value, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

@[simp] theorem value_zero (t : ℂ) : value (0 : ZCoord d) t = 0 := by simp [value]

theorem value_single (j : Fin d) (t : ℂ) : value (Pi.single j 1) t = t ^ j.val := by
  simp [value, Pi.single_apply]

/-- The EXISTING executable integral beta operation, viewed by coefficient
index. No separate companion arithmetic implementation is introduced. -/
def betaZ (a z : ZCoord d) : ZCoord d :=
  fun i => zcoeff ((nativeRing a).betaMul (List.ofFn z)) i.val

theorem nativeState_betaZ (a z : ZCoord d) :
    nativeState (betaZ a z) = rationalBetaMul (nativeRing a) (nativeState z) := by
  change rationalizeZVector d (List.ofFn (betaZ a z)) =
    rationalBetaMul (nativeRing a) (rationalizeZVector (nativeRing a).rank (List.ofFn z))
  rw [rationalBetaMul_rationalizeZVector]
  funext i
  simp [rationalizeZVector, betaZ]

theorem nativeState_add (z w : ZCoord d) : nativeState (z + w) = nativeState z + nativeState w := by
  funext i
  simp

/-- The carrier update is literally the project's existing Q(beta) affine
step after rationalizing its integral coefficients. -/
theorem nativeState_affine (a digit z : ZCoord d) :
    nativeState (betaZ a z + digit) =
      rationalBetaAffineStep (nativeRing a) (nativeState digit) (nativeState z) := by
  rw [nativeState_add, nativeState_betaZ]
  rfl

theorem realValue_native (a z : ZCoord d) (t : ℝ) :
    realValue z t = qEval (nativeRing a) t (nativeState z) := by
  simp [realValue, qEval, qcoeff_inRange, nativeState, rationalizeZVector]

private theorem sum_shift_complex (d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) (t : ℂ) :
    (∑ i : Fin d, (if i.val = 0 then 0 else f (i.val - 1)) * t ^ i.val) =
      t * ∑ k ∈ Finset.range (d - 1), f k * t ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = 0 then (0 : ℂ) else f (k - 1)) * t ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_one, Nat.add_eq_zero, one_ne_zero, and_false,
    if_false, if_true, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem sum_drop_top_complex (d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) (t : ℂ) :
    (∑ k ∈ Finset.range (d - 1), f k * t ^ k) =
      (∑ i : Fin d, f i.val * t ^ i.val) - f (d - 1) * t ^ (d - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * t ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Finset.sum_range_succ]
  simp

/-- Exact separation of the power action from the digit term, at EVERY
conjugate of the monic relation. -/
theorem value_betaZ (a z : ZCoord d) (t : ℂ)
    (root : t ^ d + value a t = 0) : value (betaZ a z) t = t * value z t := by
  by_cases hd : d = 0
  · subst d; simp [value]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let f : ℕ → ℂ := fun k => (zcoeff (List.ofFn z) k : ℂ)
  let top : ℂ := f (d - 1)
  have coord : ∀ i : Fin d, ((betaZ a z i : ℤ) : ℂ) =
      (if i.val = 0 then 0 else f (i.val - 1)) - top * (a i : ℂ) := by
    intro i
    rw [betaZ, ExactPowerBasisRing.zcoeff_betaMul_of_lt _ _ _ i.isLt]
    simp only [nativeRing, Int.cast_sub, Int.cast_mul, zcoeff_ofFn a i.val i.isLt]
    split_ifs <;> simp [f, top]
  have expansion : value (betaZ a z) t =
      t * (value z t - top * t ^ (d - 1)) - top * value a t := by
    simp only [value, coord, sub_mul, Finset.sum_sub_distrib]
    rw [sum_shift_complex d hdpos f t, sum_drop_top_complex d hdpos f t]
    simp only [f, zcoeff_ofFn z _ (Fin.isLt _)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp : t * t ^ (d - 1) = t ^ d := by rw [← pow_succ']; congr 1; omega
  rw [expansion]
  calc
    _ = t * value z t - top * (t ^ d + value a t) := by rw [← hp]; ring
    _ = _ := by rw [root]; ring

theorem realValue_add (z w : ZCoord d) (t : ℝ) :
    realValue (z + w) t = realValue z t + realValue w t := by
  simp [realValue, add_mul, Finset.sum_add_distrib]

theorem realValue_sub (z w : ZCoord d) (t : ℝ) :
    realValue (z - w) t = realValue z t - realValue w t := by
  simp [realValue, sub_mul, Finset.sum_sub_distrib]

theorem realValue_betaZ (a z : ZCoord d) (beta : ℝ)
    (root : (beta : ℂ) ^ d + value a (beta : ℂ) = 0) :
    realValue (betaZ a z) beta = beta * realValue z beta := by
  have h := value_betaZ a z (beta : ℂ) root
  rw [value_real, value_real] at h
  exact_mod_cast h

/-- The complete conjugate evaluation matrix is invertible from distinct
roots; its injectivity is proved, not requested as an additional carrier axiom. -/
theorem conjugate_injective (roots : Fin d → ℂ) (distinct : Function.Injective roots) :
    Function.Injective (fun z : ZCoord d => fun i => value z (roots i)) := by
  intro z w same
  have hz : (fun j : Fin d => ((z j - w j : ℤ) : ℂ)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero distinct
    intro i
    have h := congrFun same i
    simpa [value, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr h
  funext j
  have h : (z j : ℂ) - (w j : ℂ) = 0 := by simpa using congrFun hz j
  exact_mod_cast sub_eq_zero.mp h

def coordinateRadius (roots : Fin d → ℂ) (bounds : Fin d → ℝ) : ℤ :=
  ⌈∑ j : Fin d, ∑ i : Fin d, ‖(Matrix.vandermonde roots)⁻¹ j i‖ * bounds i⌉

def coefficientBox (R : ℤ) : Finset (ZCoord d) :=
  Fintype.piFinset fun _ => Finset.Icc (-R) R

/-- An explicit integer coefficient box from all conjugate bounds. -/
theorem mem_coefficientBox (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (bounds : Fin d → ℝ) (nonneg : ∀ i, 0 ≤ bounds i) (z : ZCoord d)
    (bounded : ∀ i, ‖value z (roots i)‖ ≤ bounds i) :
    z ∈ coefficientBox (coordinateRadius roots bounds) := by
  let V := Matrix.vandermonde roots
  have det : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr distinct)
  have recover : (V⁻¹).mulVec (fun i => value z (roots i)) = fun j => (z j : ℂ) := by
    have eval : (fun i => value z (roots i)) = V.mulVec (fun j => (z j : ℂ)) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, value]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eval, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det, Matrix.one_mulVec]
  simp only [coefficientBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have estimate : ‖(z j : ℂ)‖ ≤ ∑ i : Fin d, ‖V⁻¹ j i‖ * bounds i := by
    rw [← congrFun recover j]
    change ‖∑ i : Fin d, V⁻¹ j i * value z (roots i)‖ ≤ _
    calc
      _ ≤ ∑ i : Fin d, ‖V⁻¹ j i * value z (roots i)‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (bounded i) (norm_nonneg _)
  have row : (∑ i : Fin d, ‖V⁻¹ j i‖ * bounds i) ≤
      ∑ k : Fin d, ∑ i : Fin d, ‖V⁻¹ k i‖ * bounds i :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (nonneg i))
      (Finset.mem_univ j)
  have hz : |(z j : ℝ)| ≤ (coordinateRadius roots bounds : ℝ) := by
    have hc := Int.le_ceil (∑ k : Fin d, ∑ i : Fin d, ‖V⁻¹ k i‖ * bounds i)
    have absnorm : ‖(z j : ℂ)‖ = |(z j : ℝ)| := by norm_cast
    rw [absnorm] at estimate
    exact (estimate.trans row).trans hc
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

def boundedCoordinates (roots : Fin d → ℂ) (bounds : Fin d → ℝ) : Finset (ZCoord d) :=
  (coefficientBox (coordinateRadius roots bounds)).filter fun z =>
    ∀ i, ‖value z (roots i)‖ ≤ bounds i

theorem mem_boundedCoordinates (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (bounds : Fin d → ℝ) (nonneg : ∀ i, 0 ≤ bounds i) (z : ZCoord d) :
    z ∈ boundedCoordinates roots bounds ↔ ∀ i, ‖value z (roots i)‖ ≤ bounds i := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨mem_coefficientBox roots distinct bounds nonneg z h, h⟩

def prefixZ (lengths : Fin n → ZCoord d) (w : List (Fin n)) (j : ℕ) : ZCoord d :=
  ((w.take j).map lengths).sum

theorem realValue_prefix (lengths : Fin n → ZCoord d) (w : List (Fin n)) (j : ℕ) (beta : ℝ) :
    realValue (prefixZ lengths w j) beta = Subst.pos (fun a => realValue (lengths a) beta) w j := by
  unfold prefixZ Subst.pos
  generalize w.take j = xs
  induction xs with
  | nil => simp [realValue]
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, realValue_add, ih]

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- All possible exact prefix vectors of the finite image domain. This is
constructed before choosing any source; one source control is still shared
by all uses in the guarded graph. -/
def prefixes (word : B → List (Fin n)) (lengths : Fin n → ZCoord d) : Finset (ZCoord d) :=
  insert 0 (Finset.univ.biUnion fun b : B =>
    (Finset.range ((word b).length + 1)).image (prefixZ lengths (word b)))

def digits (word : B → List (Fin n)) (lengths : Fin n → ZCoord d) : Finset (ZCoord d) :=
  (prefixes word lengths).biUnion fun u => (prefixes word lengths).image fun v => v - u

theorem prefix_mem (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (b : B) (j : ℕ) (hj : j ≤ (word b).length) : prefixZ lengths (word b) j ∈ prefixes word lengths := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩⟩

theorem digit_mem (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (b c : B) (j k : ℕ) (hj : j ≤ (word b).length) (hk : k ≤ (word c).length) :
    prefixZ lengths (word c) k - prefixZ lengths (word b) j ∈ digits word lengths := by
  exact Finset.mem_biUnion.mpr ⟨_, prefix_mem word lengths b j hj,
    Finset.mem_image.mpr ⟨_, prefix_mem word lengths c k hk, rfl⟩⟩

def drive (word : B → List (Fin n)) (lengths : Fin n → ZCoord d) (t : ℂ) : ℝ :=
  ∑ z ∈ digits word lengths, ‖value z t‖

theorem drive_nonneg (word : B → List (Fin n)) (lengths : Fin n → ZCoord d) (t : ℂ) :
    0 ≤ drive word lengths t := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem digit_bound (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (t : ℂ) {z : ZCoord d} (hz : z ∈ digits word lengths) : ‖value z t‖ ≤ drive word lengths t := by
  unfold drive
  exact Finset.single_le_sum (fun z _ => norm_nonneg (value z t)) hz

def physicalBound (ell : Fin n → ℝ) : ℝ := 1 + ∑ a, |ell a|

theorem physicalBound_pos (ell : Fin n → ℝ) : 0 < physicalBound ell := by
  have : 0 ≤ ∑ a, |ell a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold physicalBound
  linarith

theorem overlap_bound (ell : Fin n → ℝ) (o : Subst.Overlap n) (ho : Subst.IsOverlap ell o) :
    |o.2.2| ≤ physicalBound ell := by
  have ha := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (ell a))
    (Finset.mem_univ o.1)
  have hb := Finset.single_le_sum (fun a (_ : a ∈ (Finset.univ : Finset (Fin n))) => abs_nonneg (ell a))
    (Finset.mem_univ o.2.1)
  obtain ⟨h1, h2⟩ := ho
  unfold physicalBound
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (ell o.1), le_abs_self (ell o.2.1)]

def radii (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (roots : Fin d → ℂ) (perron : Fin d) (beta : ℝ) (i : Fin d) : ℝ :=
  if i = perron then physicalBound (fun a => realValue (lengths a) beta)
  else drive word lengths (roots i) / (1 - ‖roots i‖)

theorem radii_nonneg (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (roots : Fin d → ℂ) (perron : Fin d) (beta : ℝ)
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1) :
    ∀ i, 0 ≤ radii word lengths roots perron beta i := by
  intro i
  unfold radii
  split_ifs with h
  · exact (physicalBound_pos _).le
  · exact div_nonneg (drive_nonneg _ _ _) (by linarith [contracting i h])

def carrier (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (roots : Fin d → ℂ) (perron : Fin d) (beta : ℝ) : Finset (Subst.Overlap n) :=
  ((Finset.univ : Finset (Fin n × Fin n)) ×ˢ
    boundedCoordinates roots (radii word lengths roots perron beta)).image
      fun q => ((q.1.1, q.1.2, realValue q.2 beta) : Subst.Overlap n)

theorem mem_carrier (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (roots : Fin d → ℂ) (distinct : Function.Injective roots) (perron : Fin d) (beta : ℝ)
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1) (o : Subst.Overlap n) :
    o ∈ carrier word lengths roots perron beta ↔
      ∃ z : ZCoord d, (∀ i, ‖value z (roots i)‖ ≤ radii word lengths roots perron beta i) ∧
        o.2.2 = realValue z beta := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact ⟨q.2, (mem_boundedCoordinates roots distinct _
      (radii_nonneg word lengths roots perron beta contracting) _).mp (Finset.mem_product.mp hq).2, rfl⟩
  · rintro ⟨z, hz, heq⟩
    refine Finset.mem_image.mpr ⟨((o.1, o.2.1), z), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      (mem_boundedCoordinates roots distinct _
        (radii_nonneg word lengths roots perron beta contracting) _).mpr hz⟩, ?_⟩
    show ((o.1, o.2.1, realValue z beta) : Subst.Overlap n) = o
    rw [← heq]

/-- This is the full irrational algebraic closure theorem. The root
relations derive the conjugate evolution; prefix choices derive the driving
bound. No source-specific adapters or bound on hidden original factors occur. -/
theorem carrier_closed (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    {o c : Subst.Overlap n} (ho : o ∈ carrier word lengths roots perron beta)
    (b e : B)
    (child : SubstGraph.ChildW beta (fun a => realValue (lengths a) beta) o c (word b) (word e)) :
    c ∈ carrier word lengths roots perron beta := by
  obtain ⟨z, hz, hoff⟩ := (mem_carrier word lengths roots distinct perron beta contracting o).mp ho
  obtain ⟨j, k, hj, hk, rfl, overlap⟩ := child
  let delta := prefixZ lengths (word e) k - prefixZ lengths (word b) j
  let next := betaZ a z + delta
  have beta_root : (beta : ℂ)^d + value a (beta : ℂ) = 0 := by simpa [at_beta] using root perron
  have evalnext : realValue next beta = beta * o.2.2 +
      Subst.pos (fun a => realValue (lengths a) beta) (word e) k -
      Subst.pos (fun a => realValue (lengths a) beta) (word b) j := by
    rw [realValue_add, realValue_betaZ a z beta beta_root, hoff]
    simp only [delta, realValue_sub, realValue_prefix]
    ring
  apply (mem_carrier word lengths roots distinct perron beta contracting _).mpr
  refine ⟨next, ?_, evalnext.symm⟩
  intro i
  by_cases hi : i = perron
  · subst i
    rw [at_beta, value_real, Complex.norm_real, Real.norm_eq_abs, evalnext]
    simpa [radii] using overlap_bound _ _ overlap
  · have hr := contracting i hi
    have dd : ‖value delta (roots i)‖ ≤ drive word lengths (roots i) :=
      digit_bound word lengths _ (digit_mem word lengths b e j k hj.le hk.le)
    have hzi := hz i
    simp only [radii, if_neg hi] at hzi ⊢
    calc
      ‖value next (roots i)‖ = ‖roots i * value z (roots i) + value delta (roots i)‖ := by
        rw [value_add, value_betaZ a z (roots i) (root i)]
      _ ≤ ‖roots i * value z (roots i)‖ + ‖value delta (roots i)‖ := norm_add_le _ _
      _ ≤ ‖roots i‖ * (drive word lengths (roots i) / (1 - ‖roots i‖)) + drive word lengths (roots i) := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hzi (norm_nonneg _)) dd
      _ = drive word lengths (roots i) / (1 - ‖roots i‖) := by
        have hd : 1 - ‖roots i‖ ≠ 0 := ne_of_gt (sub_pos.mpr hr)
        field_simp [hd]
        <;> ring

theorem designSeed_mem (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (roots : Fin d → ℂ) (distinct : Function.Injective roots) (perron : Fin d) (beta : ℝ)
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    {o : Subst.Overlap n} (h : o.2.2 = 0) : o ∈ carrier word lengths roots perron beta := by
  apply (mem_carrier word lengths roots distinct perron beta contracting o).mpr
  refine ⟨0, ?_, ?_⟩
  · intro i
    simpa using radii_nonneg word lengths roots perron beta contracting i
  · simpa [realValue] using h

/-- Completeness for the actual census predicate, including a safe closed
set reached from a seed that itself also reaches coincidence. This uses the
explicit algebraic carrier above, not `exists_complete_carrier`. -/
theorem carrier_complete (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    (x : SourceChoiceCounting.Source (Fin n) B) :
    SubstGraph.OwnedTrapIn word beta (fun a => realValue (lengths a) beta)
      (carrier word lengths roots perron beta)
      (SubstGraph.seedsOf (carrier word lengths roots perron beta) SubstGraph.designSeed) x ↔
    SubstGraph.OwnedTrapU word beta (fun a => realValue (lengths a) beta) SubstGraph.designSeed x := by
  open SubstGraph in
  refine ⟨ownedTrapU_of_in word beta _ _ designSeed x, ?_⟩
  rintro ⟨T, hTo, hT, v, hv, s, hs, hpath⟩
  let C := carrier word lengths roots perron beta
  let ell := fun a => realValue (lengths a) beta
  have closed : ∀ o ∈ C, ∀ c, (SubstGraph.substOf word x).IsChild beta ell o c → c ∈ C := by
    intro o ho c hc
    exact carrier_closed word lengths a roots distinct root perron beta at_beta contracting ho
      (x o.1) (x o.2.1) hc
  have seed : s ∈ C := designSeed_mem word lengths roots distinct perron beta contracting hs.2
  have lift : ∀ u w : Subst.Overlap n,
      Relation.ReflTransGen ((SubstGraph.substOf word x).IsChild beta ell) u w →
      ∀ hu : u ∈ C, ∃ hw : w ∈ C,
        Relation.ReflTransGen
          (fun p q : C => (SubstGraph.substOf word x).IsChild beta ell p.1 q.1) ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w path hu
    induction path with
    | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
    | tail _ step ih =>
      obtain ⟨hw, hp⟩ := ih
      exact ⟨closed _ hw _ step, hp.tail step⟩
  obtain ⟨hvC, hsv⟩ := lift s v hpath seed
  refine ⟨T.filter (fun o => Relation.ReflTransGen ((SubstGraph.substOf word x).IsChild beta ell) v o),
    ?_, ?_, ?_, ⟨v, hvC⟩, ?_, ⟨s, seed⟩, (SubstGraph.eval_ofPred _ x).mpr hs, hsv⟩
  · intro o ho
    exact (lift v o (Finset.mem_filter.mp ho).2 hvC).1
  · intro o ho
    exact hTo o (Finset.mem_filter.mp ho).1
  · intro o ho c hc
    exact Finset.mem_filter.mpr ⟨hT o (Finset.mem_filter.mp ho).1 c hc,
      (Finset.mem_filter.mp ho).2.tail hc⟩
  · exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩

/-- Exact census count on the explicit algebraic carrier. Applies to
irrational Pisot beta with its full conjugate data, without a degree-one
reduction or an assumption that the original source is irreducible. -/
theorem algebraic_census_count (word : B → List (Fin n)) (lengths : Fin n → ZCoord d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1) :
    ((Finset.univ.filter fun x : SourceChoiceCounting.Source (Fin n) B =>
      SubstGraph.OwnedTrapU word beta (fun a => realValue (lengths a) beta) SubstGraph.designSeed x).card : ℤ) =
    SourceChoiceCounting.mass (SourceChoiceCounting.expand
      (SourceChoiceCounting.ownedExpr
        (SubstGraph.edge word beta (fun a => realValue (lengths a) beta) (carrier word lengths roots perron beta))
        (SubstGraph.bad word beta (fun a => realValue (lengths a) beta) (carrier word lengths roots perron beta))
        (SubstGraph.seedsOf (carrier word lengths roots perron beta) SubstGraph.designSeed))) := by
  have heq := Finset.filter_congr (s := (Finset.univ : Finset (SourceChoiceCounting.Source (Fin n) B)))
    (fun x _ => (carrier_complete word lengths a roots distinct root perron beta at_beta contracting x).symm)
  rw [heq]
  exact SubstGraph.owned_count word beta _ _
    (SubstGraph.seedsOf (carrier word lengths roots perron beta) SubstGraph.designSeed)

/-- The companion relation is derived from the actual monic polynomial,
rather than supplied separately for each substitution. -/
theorem monic_root_relation (p : Polynomial ℤ) (monic : p.Monic) (t : ℂ)
    (root : (p.map (Int.castRingHom ℂ)).IsRoot t) :
    t ^ p.natDegree + value (fun j : Fin p.natDegree => p.coeff j.val) t = 0 := by
  have h : p.eval₂ (Int.castRingHom ℂ) t = 0 := by
    simpa only [Polynomial.IsRoot, Polynomial.eval_map] using root
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, monic.coeff_natDegree] at h
  simp only [map_one, one_mul] at h
  unfold value
  change t ^ p.natDegree + (∑ j : Fin p.natDegree, (p.coeff j.val : ℂ) * t ^ j.val) = 0
  rw [Fin.sum_univ_eq_sum_range (fun k => (p.coeff k : ℂ) * t ^ k)]
  change (∑ x ∈ Finset.range p.natDegree, (p.coeff x : ℂ) * t ^ x) + t ^ p.natDegree = 0 at h
  simpa only [add_comm] using h

/-- All conjugate data required by `carrier_closed` exist uniformly for
EVERY irreducible Pisot polynomial, of any degree. The irreducibility here
is of the MINIMAL polynomial defining Q(beta), not of an original n-letter
incidence matrix. Thus reducible original owners remain included. -/
theorem exists_conjugates (p : Polynomial ℤ) (beta : ℝ) (pisot : IsPisotPoly p beta)
    (irreducible : Irreducible (p.map (Int.castRingHom ℚ))) :
    ∃ roots : Fin p.natDegree → ℂ, Function.Injective roots ∧
      (∀ i, roots i ^ p.natDegree + value (fun j : Fin p.natDegree => p.coeff j.val) (roots i) = 0) ∧
      ∃ perron : Fin p.natDegree, roots perron = (beta : ℂ) ∧
        ∀ i, i ≠ perron → ‖roots i‖ < 1 := by
  let pc := p.map (Int.castRingHom ℂ)
  have sepQ := PerfectField.separable_of_irreducible irreducible
  have sep : pc.Separable := by
    have h := sepQ.map (f := algebraMap ℚ ℂ)
    have casts : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ := by
      ext z
      simp
    simpa only [Polynomial.map_map, casts] using h
  let S := pc.roots.toFinset
  have card : S.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
      ← (IsAlgClosed.splits pc).natDegree_eq_card_roots]
    exact pisot.1.natDegree_map _
  let eqv : S ≃ Fin p.natDegree := Finset.equivFinOfCardEq card
  let roots : Fin p.natDegree → ℂ := fun i => (eqv.symm i).val
  have distinct : Function.Injective roots := by
    intro i j h
    exact eqv.symm.injective (Subtype.ext h)
  have mem : ∀ i, roots i ∈ pc.roots := fun i => Multiset.mem_toFinset.mp (eqv.symm i).property
  have nonzero : pc ≠ 0 := (pisot.1.map _).ne_zero
  have hb : pc.IsRoot (beta : ℂ) :=
    (Polynomial.rootMultiplicity_pos nonzero).mp (by rw [pisot.2.2.1]; norm_num)
  have hbmem : (beta : ℂ) ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr hb)
  let perron := eqv ⟨(beta : ℂ), hbmem⟩
  have at_beta : roots perron = (beta : ℂ) := by simp [roots, perron]
  refine ⟨roots, distinct, ?_, perron, at_beta, ?_⟩
  · intro i
    exact monic_root_relation p pisot.1 (roots i) ((Polynomial.mem_roots nonzero).mp (mem i))
  · intro i hi
    apply pisot.2.2.2 (roots i) (mem i)
    intro h
    exact hi (distinct (h.trans at_beta.symm))

/-- The irrational-field census carrier follows uniformly from the
minimal polynomial and integral length coordinates. No conjugate-map
injectivity certificate is left for an instance adapter to supply. -/
theorem polynomial_carrier_complete (p : Polynomial ℤ) (beta : ℝ) (pisot : IsPisotPoly p beta)
    (irreducible : Irreducible (p.map (Int.castRingHom ℚ)))
    (word : B → List (Fin n)) (lengths : Fin n → ZCoord p.natDegree) :
    ∃ roots : Fin p.natDegree → ℂ, ∃ perron : Fin p.natDegree,
      Function.Injective roots ∧ roots perron = (beta : ℂ) ∧
      (∀ i, i ≠ perron → ‖roots i‖ < 1) ∧
      ∀ x : SourceChoiceCounting.Source (Fin n) B,
        SubstGraph.OwnedTrapIn word beta (fun a => realValue (lengths a) beta)
          (carrier word lengths roots perron beta)
          (SubstGraph.seedsOf (carrier word lengths roots perron beta) SubstGraph.designSeed) x ↔
        SubstGraph.OwnedTrapU word beta (fun a => realValue (lengths a) beta) SubstGraph.designSeed x := by
  obtain ⟨roots, distinct, root, perron, at_beta, contracting⟩ := exists_conjugates p beta pisot irreducible
  exact ⟨roots, perron, distinct, at_beta, contracting,
    carrier_complete word lengths (fun j => p.coeff j.val) roots distinct root perron beta at_beta contracting⟩

/-! ## The existing rational Q(beta) states, with one uniform denominator -/

def denominator (lengths : Fin n → QCoordinateState d) : ℕ :=
  ∏ a : Fin n, ∏ j : Fin d, (lengths a j).den

theorem denominator_pos (lengths : Fin n → QCoordinateState d) : 0 < denominator lengths :=
  Finset.prod_pos fun a _ => Finset.prod_pos fun j _ => (lengths a j).den_pos

def integralLengths (lengths : Fin n → QCoordinateState d) : Fin n → ZCoord d :=
  fun a j => (lengths a j).num * (denominator lengths / (lengths a j).den : ℕ)

theorem integralLengths_cast (lengths : Fin n → QCoordinateState d) (a : Fin n) (j : Fin d) :
    (integralLengths lengths a j : ℚ) = (denominator lengths : ℚ) * lengths a j := by
  have hd : (lengths a j).den ∣ denominator lengths :=
    (Finset.dvd_prod_of_mem (fun k : Fin d => (lengths a k).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun b : Fin n => ∏ k : Fin d, (lengths b k).den) (Finset.mem_univ a))
  obtain ⟨k, hk⟩ := hd
  have hdiv : denominator lengths / (lengths a j).den = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (lengths a j).den_pos
  unfold integralLengths
  rw [hdiv]
  push_cast
  rw [hk]
  push_cast
  have h := Rat.mul_den_eq_num (lengths a j)
  linear_combination (k : ℚ) * h.symm

theorem integralLengths_value (a : ZCoord d) (lengths : Fin n → QCoordinateState d)
    (beta : ℝ) (b : Fin n) :
    realValue (integralLengths lengths b) beta =
      (denominator lengths : ℝ) * qEval (nativeRing a) beta (lengths b) := by
  simp only [realValue, qEval, qcoeff_inRange, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (integralLengths lengths b j : ℝ) = (denominator lengths : ℝ) * (lengths b j : ℝ) := by
    exact_mod_cast integralLengths_cast lengths b j
  rw [h]
  ring

def scaleOverlap (r : ℝ) (o : Subst.Overlap n) : Subst.Overlap n := (o.1, o.2.1, r * o.2.2)

theorem scaleOverlap_inv (r : ℝ) (hr : r ≠ 0) (o : Subst.Overlap n) :
    scaleOverlap r⁻¹ (scaleOverlap r o) = o := by
  rcases o with ⟨u, v, x⟩
  simp [scaleOverlap, ← mul_assoc, hr]

theorem pos_scale (r : ℝ) (ell : Fin n → ℝ) (w : List (Fin n)) (j : ℕ) :
    Subst.pos (fun a => r * ell a) w j = r * Subst.pos ell w j := by
  unfold Subst.pos
  exact List.sum_map_mul_left _ _ _

theorem child_scale (r : ℝ) (hr : 0 < r) (beta : ℝ) (ell : Fin n → ℝ)
    (o c : Subst.Overlap n) (w v : List (Fin n))
    (hc : SubstGraph.ChildW beta ell o c w v) :
    SubstGraph.ChildW beta (fun a => r * ell a) (scaleOverlap r o) (scaleOverlap r c) w v := by
  obtain ⟨j, k, hj, hk, rfl, h1, h2⟩ := hc
  refine ⟨j, k, hj, hk, ?_, ?_, ?_⟩
  · simp only [scaleOverlap, Prod.mk.injEq, true_and, pos_scale]
    ring
  · change r * (beta * o.2.2 + Subst.pos ell v k - Subst.pos ell w j) < r * ell w[j]
    exact mul_lt_mul_of_pos_left h1 hr
  · change -(r * ell v[k]) < r * (beta * o.2.2 + Subst.pos ell v k - Subst.pos ell w j)
    simpa only [mul_neg] using mul_lt_mul_of_pos_left h2 hr

/-- Carrier in the original QCoordinateState normalization. Only the
internal finite enumeration clears denominators; the returned offsets are
in exactly the supplied Q(beta) length normalization. -/
def rationalCarrier (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (roots : Fin d → ℂ) (perron : Fin d) (beta : ℝ) : Finset (Subst.Overlap n) :=
  (carrier word (integralLengths lengths) roots perron beta).image
    (scaleOverlap (denominator lengths : ℝ)⁻¹)

theorem rationalCarrier_closed (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    {o c : Subst.Overlap n} (ho : o ∈ rationalCarrier word lengths roots perron beta)
    (b e : B) (hc : SubstGraph.ChildW beta (fun b => qEval (nativeRing a) beta (lengths b))
      o c (word b) (word e)) : c ∈ rationalCarrier word lengths roots perron beta := by
  have hp : (0 : ℝ) < denominator lengths := by exact_mod_cast denominator_pos lengths
  obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp ho
  have scaled := child_scale (denominator lengths : ℝ) hp beta
    (fun b => qEval (nativeRing a) beta (lengths b)) o c (word b) (word e) hc
  have scale_o : scaleOverlap (denominator lengths : ℝ) o = u := by
    rw [← heq]
    have h := scaleOverlap_inv (denominator lengths : ℝ)⁻¹ (inv_ne_zero hp.ne') u
    simpa only [inv_inv] using h
  rw [scale_o] at scaled
  have he : (fun b => (denominator lengths : ℝ) * qEval (nativeRing a) beta (lengths b)) =
      (fun b => realValue (integralLengths lengths b) beta) := by
    funext b
    exact (integralLengths_value a lengths beta b).symm
  rw [he] at scaled
  have hmem := carrier_closed word (integralLengths lengths) a roots distinct root perron beta
    at_beta contracting hu b e scaled
  exact Finset.mem_image.mpr ⟨scaleOverlap (denominator lengths : ℝ) c, hmem,
    scaleOverlap_inv _ hp.ne' c⟩

theorem rationalSeed_mem (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (roots : Fin d → ℂ) (distinct : Function.Injective roots) (perron : Fin d) (beta : ℝ)
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    {o : Subst.Overlap n} (h : o.2.2 = 0) : o ∈ rationalCarrier word lengths roots perron beta := by
  refine Finset.mem_image.mpr ⟨o, designSeed_mem word (integralLengths lengths) roots distinct
    perron beta contracting h, ?_⟩
  rcases o with ⟨u, v, x⟩
  simp only at h
  simp [scaleOverlap, h]

/-- A finite child-closed carrier containing the census seeds has the exact
unbounded census predicate. No claim about an unknown carrier is needed. -/
theorem complete_of_closed (word : B → List (Fin n)) (beta : ℝ) (ell : Fin n → ℝ)
    (C : Finset (Subst.Overlap n))
    (closed : ∀ o ∈ C, ∀ c, ∀ b e : B, SubstGraph.ChildW beta ell o c (word b) (word e) → c ∈ C)
    (seed : ∀ o : Subst.Overlap n, o.2.2 = 0 → o ∈ C)
    (x : SourceChoiceCounting.Source (Fin n) B) :
    SubstGraph.OwnedTrapIn word beta ell C (SubstGraph.seedsOf C SubstGraph.designSeed) x ↔
      SubstGraph.OwnedTrapU word beta ell SubstGraph.designSeed x := by
  refine ⟨SubstGraph.ownedTrapU_of_in word beta ell C SubstGraph.designSeed x, ?_⟩
  rintro ⟨T, hTo, hT, v, hv, s, hs, hpath⟩
  have close : ∀ o ∈ C, ∀ c, (SubstGraph.substOf word x).IsChild beta ell o c → c ∈ C :=
    fun o ho c hc => closed o ho c (x o.1) (x o.2.1) hc
  have lift : ∀ u w : Subst.Overlap n,
      Relation.ReflTransGen ((SubstGraph.substOf word x).IsChild beta ell) u w →
      ∀ hu : u ∈ C, ∃ hw : w ∈ C, Relation.ReflTransGen
        (fun p q : C => (SubstGraph.substOf word x).IsChild beta ell p.1 q.1) ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro u w path hu
    induction path with
    | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
    | tail _ step ih =>
      obtain ⟨hw, hp⟩ := ih
      exact ⟨close _ hw _ step, hp.tail step⟩
  obtain ⟨hvC, hsv⟩ := lift s v hpath (seed s hs.2)
  refine ⟨T.filter (fun o => Relation.ReflTransGen ((SubstGraph.substOf word x).IsChild beta ell) v o),
    ?_, ?_, ?_, ⟨v, hvC⟩, ?_, ⟨s, seed s hs.2⟩, (SubstGraph.eval_ofPred _ x).mpr hs, hsv⟩
  · intro o ho
    exact (lift v o (Finset.mem_filter.mp ho).2 hvC).1
  · intro o ho
    exact hTo o (Finset.mem_filter.mp ho).1
  · intro o ho c hc
    exact Finset.mem_filter.mpr ⟨hT o (Finset.mem_filter.mp ho).1 c hc,
      (Finset.mem_filter.mp ho).2.tail hc⟩
  · exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩

theorem rationalCarrier_complete (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    (x : SourceChoiceCounting.Source (Fin n) B) :
    SubstGraph.OwnedTrapIn word beta (fun b => qEval (nativeRing a) beta (lengths b))
      (rationalCarrier word lengths roots perron beta)
      (SubstGraph.seedsOf (rationalCarrier word lengths roots perron beta) SubstGraph.designSeed) x ↔
    SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x :=
  complete_of_closed word beta _ _
    (fun _ ho _ b e hc => rationalCarrier_closed word lengths a roots distinct root perron beta at_beta
      contracting ho b e hc)
    (fun _ h => rationalSeed_mem word lengths roots distinct perron beta contracting h) x

theorem rational_census_count (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1) :
    ((Finset.univ.filter fun x : SourceChoiceCounting.Source (Fin n) B =>
      SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x).card : ℤ) =
    SourceChoiceCounting.mass (SourceChoiceCounting.expand (SourceChoiceCounting.ownedExpr
      (SubstGraph.edge word beta (fun b => qEval (nativeRing a) beta (lengths b)) (rationalCarrier word lengths roots perron beta))
      (SubstGraph.bad word beta (fun b => qEval (nativeRing a) beta (lengths b)) (rationalCarrier word lengths roots perron beta))
      (SubstGraph.seedsOf (rationalCarrier word lengths roots perron beta) SubstGraph.designSeed))) := by
  have heq := Finset.filter_congr (s := (Finset.univ : Finset (SourceChoiceCounting.Source (Fin n) B)))
    (fun x _ => (rationalCarrier_complete word lengths a roots distinct root perron beta at_beta contracting x).symm)
  rw [heq]
  exact SubstGraph.owned_count word beta _ _
    (SubstGraph.seedsOf (rationalCarrier word lengths roots perron beta) SubstGraph.designSeed)

theorem polynomial_rational_carrier_complete (p : Polynomial ℤ) (beta : ℝ)
    (pisot : IsPisotPoly p beta) (irreducible : Irreducible (p.map (Int.castRingHom ℚ)))
    (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState p.natDegree) :
    ∃ roots : Fin p.natDegree → ℂ, ∃ perron : Fin p.natDegree,
      Function.Injective roots ∧ roots perron = (beta : ℂ) ∧
      (∀ i, i ≠ perron → ‖roots i‖ < 1) ∧
      ∀ x : SourceChoiceCounting.Source (Fin n) B,
        SubstGraph.OwnedTrapIn word beta
          (fun b => qEval (nativeRing (fun j : Fin p.natDegree => p.coeff j.val)) beta (lengths b))
          (rationalCarrier word lengths roots perron beta)
          (SubstGraph.seedsOf (rationalCarrier word lengths roots perron beta) SubstGraph.designSeed) x ↔
        SubstGraph.OwnedTrapU word beta
          (fun b => qEval (nativeRing (fun j : Fin p.natDegree => p.coeff j.val)) beta (lengths b))
          SubstGraph.designSeed x := by
  obtain ⟨roots, distinct, root, perron, at_beta, contracting⟩ := exists_conjugates p beta pisot irreducible
  exact ⟨roots, perron, distinct, at_beta, contracting,
    rationalCarrier_complete word lengths (fun j => p.coeff j.val) roots distinct root
      perron beta at_beta contracting⟩

open SourceChoiceCounting in
def censusExpr (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (perron : Fin d) (beta : ℝ) : Expr (Fin n) B :=
  ownedExpr
    (SubstGraph.edge word beta (fun b => qEval (nativeRing a) beta (lengths b))
      (rationalCarrier word lengths roots perron beta))
    (SubstGraph.bad word beta (fun b => qEval (nativeRing a) beta (lengths b))
      (rationalCarrier word lengths roots perron beta))
    (SubstGraph.seedsOf (rationalCarrier word lengths roots perron beta) SubstGraph.designSeed)

open SourceChoiceCounting in
theorem eval_censusExpr (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1) (x : Source (Fin n) B) :
    eval (censusExpr word lengths a roots perron beta) x = true ↔
      SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x := by
  rw [censusExpr, eval_ownedExpr, SubstGraph.hasOwnedTrap_iff]
  exact rationalCarrier_complete word lengths a roots distinct root perron beta at_beta contracting x

open SourceChoiceCounting in
/-- The FIRST-NEW-IMAGE identity now counts the UNBOUNDED irrational-beta
census, on one explicitly constructed carrier for the full image domain.
`valid` can impose primitivity and any other already-derived source mask.
Taking old/new word-length restrictions uses the SAME complete expression. -/
theorem rational_census_entry (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    (valid : Expr (Fin n) B) (old new : Box (Fin n) B) :
    ((Finset.univ.filter fun x : Source (Fin n) B => eval valid x = true ∧
      SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x ∧
      x ∈ points new).card : ℤ) -
    ((Finset.univ.filter fun x : Source (Fin n) B => eval valid x = true ∧
      SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x ∧
      x ∈ points old).card : ℤ) =
    ((expand (Expr.andE valid (censusExpr word lengths a roots perron beta))).map fun t =>
      t.1 * firstNew (List.ofFn fun b =>
        (((t.2 b ∩ old b).card : ℤ), ((t.2 b ∩ new b).card : ℤ)))).sum := by
  have hcount (allowed : Box (Fin n) B) :
      countExpr (Expr.andE (Expr.andE valid (censusExpr word lengths a roots perron beta)) (Expr.atom allowed)) =
        ((Finset.univ.filter fun x : Source (Fin n) B => eval valid x = true ∧
          SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x ∧
          x ∈ points allowed).card : ℤ) := by
    rw [countExpr_eq_card]
    congr 2
    apply Finset.filter_congr
    intro x _
    change (eval valid x && eval (censusExpr word lengths a roots perron beta) x &&
      decide (x ∈ points allowed)) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      eval_censusExpr word lengths a roots distinct root perron beta at_beta contracting x]
    exact and_assoc
  rw [← hcount new, ← hcount old]
  exact count_entry _ old new

open SourceChoiceCounting in
/-- The ownership inventory on the complete Q(beta) carrier. Taking image
Parikh monomials as `weight` records ORIGINAL incidence owners. -/
theorem rational_census_inventory {S : Type*} [CommRing S]
    (word : B → List (Fin n)) (lengths : Fin n → QCoordinateState d)
    (a : ZCoord d) (roots : Fin d → ℂ) (distinct : Function.Injective roots)
    (root : ∀ i, roots i ^ d + value a (roots i) = 0)
    (perron : Fin d) (beta : ℝ) (at_beta : roots perron = (beta : ℂ))
    (contracting : ∀ i, i ≠ perron → ‖roots i‖ < 1)
    (valid : Expr (Fin n) B) (weight : Fin n → B → S) :
    wmass weight (expand (Expr.andE valid (censusExpr word lengths a roots perron beta))) =
      ∑ x ∈ Finset.univ.filter (fun x : Source (Fin n) B => eval valid x = true ∧
        SubstGraph.OwnedTrapU word beta (fun b => qEval (nativeRing a) beta (lengths b)) SubstGraph.designSeed x),
          ∏ b, weight b (x b) := by
  rw [weighted_count]
  apply Finset.sum_congr
  · apply Finset.filter_congr
    intro x _
    change (eval valid x && eval (censusExpr word lengths a roots perron beta) x) = true ↔ _
    rw [Bool.and_eq_true, eval_censusExpr word lengths a roots distinct root perron beta at_beta contracting x]
  · intro x _
    rfl

end
end PisotSpec.AlgebraicOverlapCarrier
