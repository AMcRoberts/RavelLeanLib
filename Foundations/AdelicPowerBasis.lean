import Mathlib

/-!
# Exact power-basis / lattice arithmetic (`ℤ[β]`)

This is the exact arithmetic model for the power-basis order `ℤ[β]` used later in the
Dumont--Thomas and Barge--Kwapisz/Minervino--Thuswaldner constructions.  `ZVector` stores
integral power-basis coordinates, `ExactPowerBasisRing` implements multiplication by `β`
through the companion relation, and `QCoordinateState` is the faithful rational extension
of the same coordinate system.  The lemmas prove that these list-level operations agree
with ordinary additive and multiplicative power-basis arithmetic.

Nothing in this file is substitution-specific: it is the algebraic coefficient layer on
which the later return lattices, localized carriers, and finite-place realizations are
built.
-/

namespace Foundations
namespace FiniteAdelicCarrier.Executable

/-! ## 1. Exact integral power-basis arithmetic -/

abbrev ZVector := List ℤ

/-- Coordinate read with zero padding. -/
def zcoeff (v : ZVector) (i : ℕ) : ℤ := v.getD i 0

/-- Normalize an integer vector to a fixed rank. -/
def znormalize (n : ℕ) (v : ZVector) : ZVector :=
  (List.range n).map (fun i => zcoeff v i)

/-- Zero vector of a displayed rank. -/
def zzero (n : ℕ) : ZVector := List.replicate n 0

/-- Exact coordinatewise addition. -/
def zadd (n : ℕ) (x y : ZVector) : ZVector :=
  (List.range n).map (fun i => zcoeff x i + zcoeff y i)

/-- Exact coordinatewise subtraction. -/
def zsub (n : ℕ) (x y : ZVector) : ZVector :=
  (List.range n).map (fun i => zcoeff x i - zcoeff y i)

/-- Exact integer scaling. -/
def zscale (n : ℕ) (a : ℤ) (x : ZVector) : ZVector :=
  (List.range n).map (fun i => a * zcoeff x i)

/-- Integral power-basis ring `ℤ[β]` with displayed monic relation
`β^n + c_(n-1)β^(n-1)+...+c_0 = 0`.  No root search is performed. -/
structure ExactPowerBasisRing where
  rank : ℕ
  relation : ZVector
  deriving Repr, DecidableEq

namespace ExactPowerBasisRing

/-- Exact multiplication by `β` in the displayed integral power basis. -/
def betaMul (R : ExactPowerBasisRing) (x : ZVector) : ZVector :=
  let top := zcoeff x (R.rank - 1)
  (List.range R.rank).map (fun i =>
    (if i = 0 then 0 else zcoeff x (i - 1)) - top * zcoeff R.relation i)

/-- Exact multiplication by `β^k`. -/
def betaPowMul (R : ExactPowerBasisRing) : ℕ → ZVector → ZVector
  | 0, x => znormalize R.rank x
  | k + 1, x => R.betaMul (R.betaPowMul k x)

/-- Exact multiplication in `ℤ[β]`.  This is deterministic ring arithmetic,
not theorem-witness search. -/
def mul (R : ExactPowerBasisRing) (x y : ZVector) : ZVector :=
  (List.range R.rank).foldl
    (fun acc i => zadd R.rank acc
      (zscale R.rank (zcoeff x i) (R.betaPowMul i y)))
    (zzero R.rank)

/-- Pairwise products of two displayed lattice bases.  They span the product
ideal.  We do not HNF-reduce this list inside Lean. -/
def productGenerators (R : ExactPowerBasisRing)
    (I J : List ZVector) : List ZVector :=
  I.flatMap (fun x => J.map (fun y => R.mul x y))

end ExactPowerBasisRing

/-! ## 2. Fixed-rank integer-vector algebra

The exact encoder is written with lists because those vectors are serialized
and executed.  The lemmas below give that representation the small amount of
linear algebra needed by downstream path/lattice theorems.  These are
structural lemmas, not instance calculations. -/

/-! ## 5. Fixed-rank integer-vector algebra

The exact encoder is written with lists because those vectors are serialized and
executed.  The proof layer below gives that representation the small amount of
linear algebra needed by the generic path theorem.  These are structural
lemmas, not instance calculations. -/

/-- Fixed-length lists are equal when all of their zero-padded coordinates are
equal.  This is the bridge from the executable list representation to ordinary
coordinatewise algebra. -/
theorem zvector_ext_of_length_of_coeff
    {x y : ZVector} {n : ℕ}
    (hx : x.length = n) (hy : y.length = n)
    (h : ∀ i : ℕ, i < n → zcoeff x i = zcoeff y i) : x = y := by
  apply (List.ext_get_iff).2
  refine ⟨hx.trans hy.symm, ?_⟩
  intro i hix hiy
  have hi : i < n := by simpa [hx] using hix
  have hc := h i hi
  unfold zcoeff at hc
  rw [List.getD_eq_get x 0 ⟨i, hix⟩,
      List.getD_eq_get y 0 ⟨i, hiy⟩] at hc
  exact hc

@[simp] theorem znormalize_length (n : ℕ) (x : ZVector) :
    (znormalize n x).length = n := by
  simp [znormalize]

@[simp] theorem zzero_length (n : ℕ) : (zzero n).length = n := by
  simp [zzero]

@[simp] theorem zadd_length (n : ℕ) (x y : ZVector) :
    (zadd n x y).length = n := by
  simp [zadd]

@[simp] theorem zscale_length (n : ℕ) (a : ℤ) (x : ZVector) :
    (zscale n a x).length = n := by
  simp [zscale]

@[simp] theorem zcoeff_znormalize_of_lt
    (n i : ℕ) (x : ZVector) (hi : i < n) :
    zcoeff (znormalize n x) i = zcoeff x i := by
  change ((List.range n).map (fun k => zcoeff x k)).getD i 0 = zcoeff x i
  rw [List.getD_eq_getElem _ 0 (by simp [hi])]
  simp [hi]

@[simp] theorem zcoeff_zzero_of_lt (n i : ℕ) (hi : i < n) :
    zcoeff (zzero n) i = 0 := by
  unfold zcoeff zzero
  rw [List.getD_eq_getElem _ 0 (by simpa using hi)]
  simp

@[simp] theorem zcoeff_zadd_of_lt
    (n i : ℕ) (x y : ZVector) (hi : i < n) :
    zcoeff (zadd n x y) i = zcoeff x i + zcoeff y i := by
  change ((List.range n).map (fun k => zcoeff x k + zcoeff y k)).getD i 0 = _
  rw [List.getD_eq_getElem _ 0 (by simp [hi])]
  simp [hi]

@[simp] theorem zcoeff_zscale_of_lt
    (n i : ℕ) (a : ℤ) (x : ZVector) (hi : i < n) :
    zcoeff (zscale n a x) i = a * zcoeff x i := by
  change ((List.range n).map (fun k => a * zcoeff x k)).getD i 0 = _
  rw [List.getD_eq_getElem _ 0 (by simp [hi])]
  simp [hi]

@[simp] theorem znormalize_zzero (n : ℕ) :
    znormalize n (zzero n) = zzero n := by
  apply zvector_ext_of_length_of_coeff
      (znormalize_length n (zzero n)) (zzero_length n)
  intro i hi
  simp [hi]

@[simp] theorem zadd_zzero_left (n : ℕ) (x : ZVector) :
    zadd n (zzero n) x = znormalize n x := by
  apply zvector_ext_of_length_of_coeff
      (zadd_length n (zzero n) x) (znormalize_length n x)
  intro i hi
  simp [hi]

@[simp] theorem zadd_zzero_right (n : ℕ) (x : ZVector) :
    zadd n x (zzero n) = znormalize n x := by
  apply zvector_ext_of_length_of_coeff
      (zadd_length n x (zzero n)) (znormalize_length n x)
  intro i hi
  simp [hi]

@[simp] theorem zscale_zero (n : ℕ) (x : ZVector) :
    zscale n 0 x = zzero n := by
  apply zvector_ext_of_length_of_coeff
      (zscale_length n 0 x) (zzero_length n)
  intro i hi
  simp [hi]

@[simp] theorem zscale_one (n : ℕ) (x : ZVector) :
    zscale n 1 x = znormalize n x := by
  apply zvector_ext_of_length_of_coeff
      (zscale_length n 1 x) (znormalize_length n x)
  intro i hi
  simp [hi]

 theorem zadd_assoc_fixed (n : ℕ) (x y z : ZVector) :
    zadd n (zadd n x y) z = zadd n x (zadd n y z) := by
  apply zvector_ext_of_length_of_coeff
      (zadd_length n (zadd n x y) z) (zadd_length n x (zadd n y z))
  intro i hi
  simp [hi, add_assoc]

 theorem zadd_comm_fixed (n : ℕ) (x y : ZVector) :
    zadd n x y = zadd n y x := by
  apply zvector_ext_of_length_of_coeff
      (zadd_length n x y) (zadd_length n y x)
  intro i hi
  simp [hi, add_comm]

 theorem zscale_add_scalar (n : ℕ) (a b : ℤ) (x : ZVector) :
    zscale n (a + b) x = zadd n (zscale n a x) (zscale n b x) := by
  apply zvector_ext_of_length_of_coeff
      (zscale_length n (a + b) x)
      (zadd_length n (zscale n a x) (zscale n b x))
  intro i hi
  simp [hi, add_mul]

 theorem zscale_zadd (n : ℕ) (a : ℤ) (x y : ZVector) :
    zscale n a (zadd n x y) =
      zadd n (zscale n a x) (zscale n a y) := by
  apply zvector_ext_of_length_of_coeff
      (zscale_length n a (zadd n x y))
      (zadd_length n (zscale n a x) (zscale n a y))
  intro i hi
  simp [hi, mul_add]

/-- Multiplication by beta is genuinely additive on the executable fixed-rank
representation. -/
@[simp] theorem ExactPowerBasisRing.betaMul_length
    (R : ExactPowerBasisRing) (x : ZVector) :
    (R.betaMul x).length = R.rank := by
  simp [ExactPowerBasisRing.betaMul]

@[simp] theorem ExactPowerBasisRing.zcoeff_betaMul_of_lt
    (R : ExactPowerBasisRing) (x : ZVector) (i : ℕ) (hi : i < R.rank) :
    zcoeff (R.betaMul x) i =
      (if i = 0 then 0 else zcoeff x (i - 1)) -
        zcoeff x (R.rank - 1) * zcoeff R.relation i := by
  change ((List.range R.rank).map (fun k =>
    (if k = 0 then 0 else zcoeff x (k - 1)) -
      zcoeff x (R.rank - 1) * zcoeff R.relation k)).getD i 0 = _
  rw [List.getD_eq_getElem _ 0 (by simp [hi])]
  simp [hi]

/-- Multiplication by beta is genuinely additive on the executable fixed-rank
representation. -/
theorem ExactPowerBasisRing.betaMul_zadd
    (R : ExactPowerBasisRing) (x y : ZVector) :
    R.betaMul (zadd R.rank x y) =
      zadd R.rank (R.betaMul x) (R.betaMul y) := by
  apply zvector_ext_of_length_of_coeff (n := R.rank)
  · exact R.betaMul_length _
  · simp
  · intro i hi
    have hpos : 0 < R.rank := Nat.zero_lt_of_lt hi
    have htop : R.rank - 1 < R.rank := by omega
    rw [R.zcoeff_betaMul_of_lt _ i hi, zcoeff_zadd_of_lt _ _ _ _ hi,
      R.zcoeff_betaMul_of_lt _ i hi, R.zcoeff_betaMul_of_lt _ i hi]
    by_cases hi0 : i = 0
    · simp [hi0, htop]
      ring
    · have him1 : i - 1 < R.rank := by omega
      simp [hi0, him1, htop]
      ring

/-- Multiplication by beta commutes with integral scalar multiplication. -/
theorem ExactPowerBasisRing.betaMul_zscale
    (R : ExactPowerBasisRing) (a : ℤ) (x : ZVector) :
    R.betaMul (zscale R.rank a x) = zscale R.rank a (R.betaMul x) := by
  apply zvector_ext_of_length_of_coeff (n := R.rank)
  · exact R.betaMul_length _
  · simp
  · intro i hi
    have hpos : 0 < R.rank := Nat.zero_lt_of_lt hi
    have htop : R.rank - 1 < R.rank := by omega
    rw [R.zcoeff_betaMul_of_lt _ i hi, zcoeff_zscale_of_lt _ _ _ _ hi,
      R.zcoeff_betaMul_of_lt _ i hi]
    by_cases hi0 : i = 0
    · simp [hi0, htop]
      ring
    · have him1 : i - 1 < R.rank := by omega
      simp [hi0, him1, htop]
      ring

/-! ## 2b. Scale-covariance of ring multiplication

These lemmas are the generic reason a single displayed ideal-power step
certificate, once checked at "scale 1", automatically re-validates at every
integer scale `a` of its source lattice: `mul`/`productGenerators` are
ℤ-bilinear, for *any* `ExactPowerBasisRing`, not a fact special to one
concrete ring. This turns "prove the tower step at every exponent" into "prove
one base step per residue class mod `rank`, then scale it." -/

/-- Scaling composes exactly, on any fixed rank. -/
theorem zscale_zscale (n : ℕ) (a b : ℤ) (x : ZVector) :
    zscale n a (zscale n b x) = zscale n (a * b) x := by
  apply zvector_ext_of_length_of_coeff
      (zscale_length n a (zscale n b x)) (zscale_length n (a * b) x)
  intro i hi
  simp [hi]
  ring

/-- Normalization commutes with scaling: both are coordinatewise operations. -/
theorem znormalize_zscale (n : ℕ) (a : ℤ) (x : ZVector) :
    znormalize n (zscale n a x) = zscale n a (znormalize n x) := by
  apply zvector_ext_of_length_of_coeff
      (znormalize_length n (zscale n a x)) (zscale_length n a (znormalize n x))
  intro i hi
  rw [zcoeff_znormalize_of_lt n i _ hi, zcoeff_zscale_of_lt n i a x hi,
    zcoeff_zscale_of_lt n i a _ hi, zcoeff_znormalize_of_lt n i x hi]

/-- Multiplication by `β^k` commutes with integral scalar multiplication, for
every `k`. -/
theorem ExactPowerBasisRing.betaPowMul_zscale
    (R : ExactPowerBasisRing) (k : ℕ) (a : ℤ) (x : ZVector) :
    R.betaPowMul k (zscale R.rank a x) = zscale R.rank a (R.betaPowMul k x) := by
  induction k generalizing x with
  | zero => simp [ExactPowerBasisRing.betaPowMul, znormalize_zscale]
  | succ k ih =>
      show R.betaMul (R.betaPowMul k (zscale R.rank a x)) =
        zscale R.rank a (R.betaMul (R.betaPowMul k x))
      rw [ih, R.betaMul_zscale]

/-- Ring multiplication is ℤ-linear in its left argument. -/
theorem ExactPowerBasisRing.mul_zscale_left
    (R : ExactPowerBasisRing) (a : ℤ) (x y : ZVector) :
    R.mul (zscale R.rank a x) y = zscale R.rank a (R.mul x y) := by
  unfold ExactPowerBasisRing.mul
  suffices hgen : ∀ l : List ℕ, (∀ i ∈ l, i < R.rank) → ∀ acc : ZVector,
      l.foldl (fun acc i => zadd R.rank acc
        (zscale R.rank (zcoeff (zscale R.rank a x) i) (R.betaPowMul i y)))
        (zscale R.rank a acc) =
      zscale R.rank a
        (l.foldl (fun acc i => zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) acc) by
    have hstart : zscale R.rank a (zzero R.rank) = zzero R.rank := by
      apply zvector_ext_of_length_of_coeff
        (zscale_length _ _ _) (zzero_length _)
      intro i hi
      rw [zcoeff_zscale_of_lt _ _ _ _ hi, zcoeff_zzero_of_lt _ _ hi, mul_zero]
    have hbound : ∀ i ∈ List.range R.rank, i < R.rank := fun i hi => by simpa using hi
    have := hgen (List.range R.rank) hbound (zzero R.rank)
    rw [hstart] at this
    exact this
  intro l
  induction l with
  | nil => intro _ acc; rfl
  | cons i tail ih =>
      intro hbound acc
      simp only [List.foldl_cons]
      have hi : i < R.rank := hbound i (by simp)
      have htail : ∀ j ∈ tail, j < R.rank := fun j hj => hbound j (by simp [hj])
      rw [zcoeff_zscale_of_lt _ _ _ _ hi]
      have hstep : zadd R.rank (zscale R.rank a acc)
          (zscale R.rank (a * zcoeff x i) (R.betaPowMul i y)) =
        zscale R.rank a (zadd R.rank acc
          (zscale R.rank (zcoeff x i) (R.betaPowMul i y))) := by
        rw [← zscale_zscale R.rank a (zcoeff x i) (R.betaPowMul i y), zscale_zadd]
      rw [hstep]
      exact ih htail _

/-! ## 3. `znormalize` on an already-correctly-sized vector -/

/-- Normalizing a serialized vector already having the requested rank changes
nothing.  This proof helper is deliberately generic. -/
theorem znormalize_eq_self_of_length (n : ℕ) (x : ZVector)
    (hx : x.length = n) : znormalize n x = x := by
  apply zvector_ext_of_length_of_coeff (znormalize_length n x) hx
  intro i hi
  exact zcoeff_znormalize_of_lt n i x hi

/-! ## 4. Faithful rational realization of an exact power-basis state -/

abbrev QCoordinateState (n : ℕ) := Fin n → ℚ

/-- Faithful rational realization of the first `n` coordinates of an exact
integer vector.  Zero padding agrees with the constructor's `zcoeff` API. -/
def rationalizeZVector (n : ℕ) (x : ZVector) : QCoordinateState n :=
  fun i => (zcoeff x i : ℚ)

@[simp] theorem rationalizeZVector_apply
    (n : ℕ) (x : ZVector) (i : Fin n) :
    rationalizeZVector n x i = (zcoeff x i : ℚ) := rfl

/-- Rationalization loses no information in the displayed coordinate window.
Thus exact equality tests needed by the finite constructor can remain over
`ℤ`/`ℚ`; no number-field or real embedding is required merely to compare
power-basis states. -/
theorem rationalizeZVector_eq_iff
    (n : ℕ) (x y : ZVector) :
    rationalizeZVector n x = rationalizeZVector n y ↔
      ∀ i : Fin n, zcoeff x i = zcoeff y i := by
  constructor
  · intro h i
    have hiQ : (zcoeff x i : ℚ) = (zcoeff y i : ℚ) := by
      simpa [rationalizeZVector] using congrFun h i
    exact_mod_cast hiQ
  · intro h
    funext i
    exact congrArg (fun z : ℤ => (z : ℚ)) (h i)

/-! ## 5. Direct rational `β`-action, additive/scalar structure -/

def qcoeff {n : ℕ} (x : QCoordinateState n) (i : ℕ) : ℚ :=
  if h : i < n then x ⟨i, h⟩ else 0

@[simp] theorem qcoeff_inRange {n : ℕ} (x : QCoordinateState n)
    (i : Fin n) : qcoeff x i = x i := by
  simp [qcoeff, i.isLt]

/-- Direct multiplication by `β` on the displayed rational power basis.  This
is the same companion-matrix rule as `ExactPowerBasisRing.betaMul`, now carried
out in `ℚ` and still entirely independent of any embedding of `β`. -/
def rationalBetaMul (R : ExactPowerBasisRing)
    (x : QCoordinateState R.rank) : QCoordinateState R.rank :=
  fun i =>
    (if i.1 = 0 then 0 else qcoeff x (i.1 - 1)) -
      qcoeff x (R.rank - 1) * (zcoeff R.relation i.1 : ℚ)

/-- A zero constant coefficient removes the zeroth coordinate from beta's range. -/
theorem rationalBetaMul_zeroCoordinate_of_constant_zero
    (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hzero : zcoeff R.relation 0 = 0) (x : QCoordinateState R.rank) :
    rationalBetaMul R x ⟨0, hn⟩ = 0 := by
  simp [rationalBetaMul, hzero]

theorem rationalBetaMul_not_surjective_of_constant_zero
    (R : ExactPowerBasisRing) (hn : 0 < R.rank)
    (hzero : zcoeff R.relation 0 = 0) :
    ¬ Function.Surjective (rationalBetaMul R) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (Pi.single (⟨0, hn⟩ : Fin R.rank) 1)
  have hcoord := congrFun hx ⟨0, hn⟩
  rw [rationalBetaMul_zeroCoordinate_of_constant_zero R hn hzero] at hcoord
  simp at hcoord

/-- The direct rational beta action is exactly the rational realization of the
integral constructor action. Thus passing from the integral state to `ℚ`
commutes with the fundamental algebraic update of the exact machine. -/
theorem rationalBetaMul_rationalizeZVector
    (R : ExactPowerBasisRing) (x : ZVector) :
    rationalBetaMul R (rationalizeZVector R.rank x) =
      rationalizeZVector R.rank (R.betaMul x) := by
  funext i
  have hi : i.1 < R.rank := i.2
  have hrank : 0 < R.rank := by omega
  have htop : R.rank - 1 < R.rank := by omega
  have him1 : i.1 - 1 < R.rank := by omega
  rw [rationalizeZVector_apply, R.zcoeff_betaMul_of_lt x i.1 hi]
  simp only [rationalBetaMul]
  rw [show qcoeff (rationalizeZVector R.rank x) (R.rank - 1) =
      (zcoeff x (R.rank - 1) : ℚ) by
        simp [qcoeff, htop],
    show qcoeff (rationalizeZVector R.rank x) (i.1 - 1) =
      (zcoeff x (i.1 - 1) : ℚ) by
        simp [qcoeff, him1]]
  by_cases hi0 : i.1 = 0 <;> simp [hi0]

/-! ## 5b. Evaluation at a real root: `rationalBetaMul` becomes multiplication

`qEval R lam x` is the Horner evaluation of the power-basis state `x` at a
real number `lam`. If `lam` satisfies the ring's own defining relation
(`lam^rank = -Σ relation(i)·lam^i`, i.e. `lam` is a root of the monic minimal
polynomial `X^rank + Σ relation(i)X^i`), then evaluation at `lam` intertwines
`rationalBetaMul` with literal multiplication by `lam`. This is pure algebra:
no eigenvector, no Perron data, no root isolation is needed for this half of
`QNativeExpandingRealization.beta`. -/

/-- Generic sum-shift fact used to unwind `rationalBetaMul`'s "drop the top
coefficient, shift the rest up by one" recursion against a Horner sum. Stated
for an arbitrary `n : ℕ` (not tied to any dependent `Fin`-indexed object) so
substituting `n = m + 1` is safe. -/
theorem sum_shift_eq (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) (lam : ℝ) :
    (∑ i : Fin n, (if i.1 = 0 then (0 : ℝ) else f (i.1 - 1)) * lam ^ (i : ℕ)) =
      lam * ∑ k ∈ Finset.range (n - 1), f k * lam ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k = 0 then (0 : ℝ) else f (k - 1)) * lam ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_one, Nat.add_eq_zero, one_ne_zero, and_false, if_false,
    if_true, zero_mul, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Generic complement of `sum_shift_eq`: dropping the top term of a Horner
sum. Stated for a free `n : ℕ` for the same reason. -/
theorem sum_range_pred_eq (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ) (lam : ℝ) :
    (∑ k ∈ Finset.range (n - 1), f k * lam ^ k) =
      (∑ i : Fin n, f i.1 * lam ^ (i : ℕ)) - f (n - 1) * lam ^ (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k * lam ^ k)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ]
  simp only [Nat.succ_sub_one]
  ring

/-- Horner evaluation of a rational power-basis state at a real number `lam`. -/
noncomputable def qEval (R : ExactPowerBasisRing) (lam : ℝ)
    (x : QCoordinateState R.rank) : ℝ :=
  ∑ i : Fin R.rank, (qcoeff x i : ℝ) * lam ^ (i : ℕ)

/-- The core algebraic identity: evaluating `rationalBetaMul`'s output at a
root `lam` of the ring's relation is the same as multiplying the evaluation
of the input by `lam`. This is exactly "multiplying a power-basis number by
`β` and then evaluating at `β = lam` is the same as evaluating first and then
multiplying by `lam`" -- an identity of the relation, not a spectral fact. -/
theorem qEval_rationalBetaMul (R : ExactPowerBasisRing) (hn : 0 < R.rank) (lam : ℝ)
    (hroot : lam ^ R.rank =
      -∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ))
    (x : QCoordinateState R.rank) :
    qEval R lam (rationalBetaMul R x) = lam * qEval R lam x := by
  show ∑ i : Fin R.rank, (qcoeff (rationalBetaMul R x) i : ℝ) * lam ^ (i : ℕ) =
      lam * ∑ i : Fin R.rank, (qcoeff x i : ℝ) * lam ^ (i : ℕ)
  have hkey : (∑ i : Fin R.rank, (qcoeff (rationalBetaMul R x) i : ℝ) * lam ^ (i : ℕ)) =
      (∑ i : Fin R.rank,
        (if i.1 = 0 then (0 : ℝ) else (qcoeff x (i.1 - 1) : ℝ)) * lam ^ (i : ℕ)) -
        (qcoeff x (R.rank - 1) : ℝ) *
          ∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [qcoeff_inRange]
    show (((if i.1 = 0 then 0 else qcoeff x (i.1 - 1)) -
        qcoeff x (R.rank - 1) * (zcoeff R.relation i.1 : ℚ) : ℚ) : ℝ) * lam ^ (i : ℕ) = _
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0, if_pos hi0]; push_cast; ring
    · rw [if_neg hi0, if_neg hi0]; push_cast; ring
  have hroot' : (∑ i : Fin R.rank, (zcoeff R.relation i : ℝ) * lam ^ (i : ℕ)) =
      -lam ^ R.rank := by linarith [hroot]
  rw [hkey, hroot', mul_neg, sub_neg_eq_add]
  have hshift := sum_shift_eq R.rank hn (fun k => (qcoeff x k : ℝ)) lam
  rw [hshift]
  have hlast := sum_range_pred_eq R.rank hn (fun k => (qcoeff x k : ℝ)) lam
  rw [hlast]
  show _ = lam * ∑ i : Fin R.rank, (qcoeff x i : ℝ) * lam ^ (i : ℕ)
  have hpow : lam * lam ^ (R.rank - 1) = lam ^ R.rank := by
    rw [← pow_succ']
    congr 1
    omega
  rw [← hpow]
  ring

/-! ## 6. Iterated rational `β`-action, affine digit updates, finite orbits -/

@[simp] theorem qcoeff_zero {n : ℕ} (i : ℕ) :
    qcoeff (0 : QCoordinateState n) i = 0 := by
  simp [qcoeff]

@[simp] theorem qcoeff_add {n : ℕ} (x y : QCoordinateState n) (i : ℕ) :
    qcoeff (x + y) i = qcoeff x i + qcoeff y i := by
  by_cases h : i < n <;> simp [qcoeff, h]

@[simp] theorem qcoeff_sub {n : ℕ} (x y : QCoordinateState n) (i : ℕ) :
    qcoeff (x - y) i = qcoeff x i - qcoeff y i := by
  by_cases h : i < n <;> simp [qcoeff, h]

@[simp] theorem qcoeff_smul {n : ℕ} (a : ℚ)
    (x : QCoordinateState n) (i : ℕ) :
    qcoeff (a • x) i = a * qcoeff x i := by
  simp [qcoeff]

@[simp] theorem rationalBetaMul_zero (R : ExactPowerBasisRing) :
    rationalBetaMul R (0 : QCoordinateState R.rank) = 0 := by
  funext i
  simp [rationalBetaMul]

@[simp] theorem rationalBetaMul_add (R : ExactPowerBasisRing)
    (x y : QCoordinateState R.rank) :
    rationalBetaMul R (x + y) = rationalBetaMul R x + rationalBetaMul R y := by
  funext i
  by_cases hi0 : i.1 = 0 <;>
    simp [rationalBetaMul, hi0, qcoeff_add] <;> ring

@[simp] theorem rationalBetaMul_sub (R : ExactPowerBasisRing)
    (x y : QCoordinateState R.rank) :
    rationalBetaMul R (x - y) = rationalBetaMul R x - rationalBetaMul R y := by
  funext i
  by_cases hi0 : i.1 = 0 <;>
    simp [rationalBetaMul, hi0, qcoeff_sub] <;> ring

@[simp] theorem rationalBetaMul_smul (R : ExactPowerBasisRing)
    (a : ℚ) (x : QCoordinateState R.rank) :
    rationalBetaMul R (a • x) = a • rationalBetaMul R x := by
  funext i
  by_cases hi0 : i.1 = 0 <;>
    simp [rationalBetaMul, hi0, qcoeff_smul] <;> ring

/-- Iterated multiplication by `β` entirely in the finite rational coordinate
state.  Unlike the integral `betaPowMul`, no normalization is needed at depth
zero because the state already has exactly `rank` coordinates. -/
def rationalBetaPowMul (R : ExactPowerBasisRing) :
    ℕ → QCoordinateState R.rank → QCoordinateState R.rank
  | 0, x => x
  | k + 1, x => rationalBetaMul R (rationalBetaPowMul R k x)

@[simp] theorem rationalBetaPowMul_zero (R : ExactPowerBasisRing)
    (x : QCoordinateState R.rank) : rationalBetaPowMul R 0 x = x := rfl

@[simp] theorem rationalBetaPowMul_succ (R : ExactPowerBasisRing)
    (k : ℕ) (x : QCoordinateState R.rank) :
    rationalBetaPowMul R (k + 1) x =
      rationalBetaMul R (rationalBetaPowMul R k x) := rfl

@[simp] theorem rationalBetaPowMul_add (R : ExactPowerBasisRing)
    (k : ℕ) (x y : QCoordinateState R.rank) :
    rationalBetaPowMul R k (x + y) =
      rationalBetaPowMul R k x + rationalBetaPowMul R k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [rationalBetaPowMul, ih]

@[simp] theorem rationalBetaPowMul_smul (R : ExactPowerBasisRing)
    (k : ℕ) (a : ℚ) (x : QCoordinateState R.rank) :
    rationalBetaPowMul R k (a • x) =
      a • rationalBetaPowMul R k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [rationalBetaPowMul, ih]

/-- Iterated rational `β`-action is exactly the rationalization of iterated
integral `β`-action.  This is the main constructor seam for moving a finite
exact state into `ℚ` without changing its dynamics. -/
theorem rationalBetaPowMul_rationalizeZVector
    (R : ExactPowerBasisRing) (k : ℕ) (x : ZVector) :
    rationalBetaPowMul R k (rationalizeZVector R.rank x) =
      rationalizeZVector R.rank (R.betaPowMul k x) := by
  induction k with
  | zero =>
      funext i
      simp [rationalBetaPowMul, ExactPowerBasisRing.betaPowMul,
        rationalizeZVector_apply, zcoeff_znormalize_of_lt, i.isLt]
  | succ k ih =>
      simp [rationalBetaPowMul, ExactPowerBasisRing.betaPowMul, ih,
        rationalBetaMul_rationalizeZVector]

/-- Rational affine constructor step corresponding to the integral update
`x ↦ β*x + digit`.  Both state and digit remain exact finite data. -/
def rationalBetaAffineStep (R : ExactPowerBasisRing)
    (digit state : QCoordinateState R.rank) : QCoordinateState R.rank :=
  rationalBetaMul R state + digit

@[simp] theorem rationalBetaAffineStep_zeroDigit
    (R : ExactPowerBasisRing) (state : QCoordinateState R.rank) :
    rationalBetaAffineStep R 0 state = rationalBetaMul R state := by
  simp [rationalBetaAffineStep]

/-- One rational affine update commutes with rationalization of the matching
integral constructor update. -/
theorem rationalBetaAffineStep_rationalizeZVector
    (R : ExactPowerBasisRing) (digit state : ZVector) :
    rationalBetaAffineStep R
        (rationalizeZVector R.rank digit)
        (rationalizeZVector R.rank state) =
      rationalizeZVector R.rank
        (zadd R.rank (R.betaMul state) digit) := by
  funext i
  have hi : i.1 < R.rank := i.2
  simp only [rationalBetaAffineStep, Pi.add_apply,
    rationalBetaMul_rationalizeZVector, rationalizeZVector_apply]
  rw [zcoeff_zadd_of_lt R.rank i.1 (R.betaMul state) digit hi]
  norm_num

/-- Run a list of exact rational digits through the affine `β`-constructor.
The head digit is consumed first. -/
def rationalBetaAffineRun (R : ExactPowerBasisRing) :
    List (QCoordinateState R.rank) → QCoordinateState R.rank →
      QCoordinateState R.rank
  | [], state => state
  | digit :: digits, state =>
      rationalBetaAffineRun R digits (rationalBetaAffineStep R digit state)

@[simp] theorem rationalBetaAffineRun_nil
    (R : ExactPowerBasisRing) (state : QCoordinateState R.rank) :
    rationalBetaAffineRun R [] state = state := rfl

@[simp] theorem rationalBetaAffineRun_cons
    (R : ExactPowerBasisRing) (digit : QCoordinateState R.rank)
    (digits : List (QCoordinateState R.rank))
    (state : QCoordinateState R.rank) :
    rationalBetaAffineRun R (digit :: digits) state =
      rationalBetaAffineRun R digits (rationalBetaAffineStep R digit state) := rfl

/-- Integral companion runner used only to state the exact commuting theorem
for the rational runner. -/
def integralBetaAffineRun (R : ExactPowerBasisRing) :
    List ZVector → ZVector → ZVector
  | [], state => znormalize R.rank state
  | digit :: digits, state =>
      integralBetaAffineRun R digits
        (zadd R.rank (R.betaMul state) digit)

/-- Running a whole finite digit word in rational coordinates gives exactly the
rationalization of the corresponding integral run. -/
theorem rationalBetaAffineRun_rationalize
    (R : ExactPowerBasisRing) (digits : List ZVector) (state : ZVector) :
    rationalBetaAffineRun R (digits.map (rationalizeZVector R.rank))
        (rationalizeZVector R.rank state) =
      rationalizeZVector R.rank (integralBetaAffineRun R digits state) := by
  induction digits generalizing state with
  | nil =>
      funext i
      simp [rationalBetaAffineRun, integralBetaAffineRun,
        rationalizeZVector_apply, zcoeff_znormalize_of_lt, i.isLt]
  | cons digit digits ih =>
      simp only [List.map_cons, rationalBetaAffineRun_cons,
        integralBetaAffineRun]
      rw [rationalBetaAffineStep_rationalizeZVector]
      exact ih (zadd R.rank (R.betaMul state) digit)

/-- Finite orbit prefix of a rational state under multiplication by `β`.
Useful for KS diagnostics without invoking any number-field or real embedding. -/
def rationalBetaOrbit (R : ExactPowerBasisRing)
    (N : ℕ) (x : QCoordinateState R.rank) :
    List (QCoordinateState R.rank) :=
  (List.range N).map (fun k => rationalBetaPowMul R k x)

@[simp] theorem rationalBetaOrbit_length
    (R : ExactPowerBasisRing) (N : ℕ) (x : QCoordinateState R.rank) :
    (rationalBetaOrbit R N x).length = N := by
  simp [rationalBetaOrbit]

/-- Right inverse of `rationalBetaMul`, valid whenever the ring's relation has
non-zero constant term (equivalently: the incidence matrix is non-singular).
This is what turns `emit`/`advance` into a genuine two-sided algebraic
decomposition instead of a state-independent stub. -/
def betaInv (R : ExactPowerBasisRing) (y : QCoordinateState R.rank) :
    QCoordinateState R.rank :=
  fun j =>
    if _ : j.1 + 1 < R.rank then
      qcoeff y (j.1 + 1) + (zcoeff R.relation (j.1 + 1) : ℚ) *
        (-(qcoeff y 0) / (zcoeff R.relation 0 : ℚ))
    else
      -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ)

theorem rationalBetaMul_betaInv (R : ExactPowerBasisRing)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hn : 0 < R.rank)
    (y : QCoordinateState R.rank) :
    rationalBetaMul R (betaInv R y) = y := by
  funext i
  simp only [rationalBetaMul]
  by_cases hi0 : i.1 = 0
  · have hxlast : betaInv R y ⟨R.rank - 1, by omega⟩ =
        -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      unfold betaInv
      rw [dif_neg (show ¬ (R.rank - 1 + 1 < R.rank) by omega)]
    have heval : qcoeff (betaInv R y) (R.rank - 1) = -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      have := hxlast
      simpa [qcoeff, show R.rank - 1 < R.rank by omega] using this
    rw [if_pos hi0, heval]
    have hi0' : (zcoeff R.relation i.1 : ℚ) = (zcoeff R.relation 0 : ℚ) := by rw [hi0]
    rw [hi0']
    rw [show y i = qcoeff y 0 from by rw [← qcoeff_inRange y i, hi0]]
    field_simp
    ring
  · have hxlast : qcoeff (betaInv R y) (R.rank - 1) = -(qcoeff y 0) / (zcoeff R.relation 0 : ℚ) := by
      unfold betaInv
      simp only [qcoeff, show R.rank - 1 < R.rank by omega, dif_pos]
      rw [dif_neg (show ¬ (R.rank - 1 + 1 < R.rank) by omega)]
    have him1 : qcoeff (betaInv R y) (i.1 - 1) =
        qcoeff y i.1 + (zcoeff R.relation i.1 : ℚ) *
          (-(qcoeff y 0) / (zcoeff R.relation 0 : ℚ)) := by
      have hival : i.1 - 1 + 1 = i.1 := by omega
      unfold betaInv
      have hlt : i.1 - 1 < R.rank := by omega
      simp only [qcoeff, hlt, dif_pos]
      rw [dif_pos (by omega)]
      rw [hival]
    rw [if_neg hi0, him1, hxlast, qcoeff_inRange]
    ring

def betaInvPow (R : ExactPowerBasisRing) : ℕ →
    QCoordinateState R.rank → QCoordinateState R.rank
  | 0, y => y
  | k + 1, y => betaInvPow R k (betaInv R y)

theorem rationalBetaPowMul_betaInvPow (R : ExactPowerBasisRing)
    (hrel0 : (zcoeff R.relation 0 : ℚ) ≠ 0) (hn : 0 < R.rank) (k : ℕ)
    (y : QCoordinateState R.rank) :
    rationalBetaPowMul R k (betaInvPow R k y) = y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
      show rationalBetaMul R (rationalBetaPowMul R k (betaInvPow R k (betaInv R y))) = y
      rw [ih (betaInv R y)]
      exact rationalBetaMul_betaInv R hrel0 hn y

structure BetaInverseArtifact (R : ExactPowerBasisRing) where
  inverse : QCoordinateState R.rank → QCoordinateState R.rank
  inverse_eq : inverse = betaInv R
  right_inverse : ∀ y, rationalBetaMul R (inverse y) = y

structure BetaInverseObstruction (R : ExactPowerBasisRing) where
  target : QCoordinateState R.rank
  no_preimage : ¬ ∃ x, rationalBetaMul R x = target

theorem BetaInverseObstruction.noArtifact {R : ExactPowerBasisRing}
    (obstruction : BetaInverseObstruction R) : ¬ Nonempty (BetaInverseArtifact R) := by
  rintro ⟨artifact⟩
  exact obstruction.no_preimage ⟨artifact.inverse obstruction.target,
    artifact.right_inverse obstruction.target⟩

def constructBetaInverse (R : ExactPowerBasisRing) :
    Except (BetaInverseObstruction R) (BetaInverseArtifact R) :=
  if h : 0 < R.rank ∧ zcoeff R.relation 0 = 0 then
    .error
      { target := Pi.single ⟨0, h.1⟩ 1
        no_preimage := by
          rintro ⟨x, hx⟩
          have hcoord := congrFun hx ⟨0, h.1⟩
          rw [rationalBetaMul_zeroCoordinate_of_constant_zero R h.1 h.2] at hcoord
          simp at hcoord }
  else
    .ok
      { inverse := betaInv R
        inverse_eq := rfl
        right_inverse := by
          intro y
          funext i
          have hn : 0 < R.rank := Nat.zero_lt_of_lt i.isLt
          have hne : (zcoeff R.relation 0 : ℚ) ≠ 0 := by
            intro hz
            apply h
            refine ⟨hn, ?_⟩
            exact_mod_cast hz
          exact congrFun (rationalBetaMul_betaInv R hne hn y) i }

theorem constructBetaInverse_ok_of_nonzero_constant
    (R : ExactPowerBasisRing) (hne : zcoeff R.relation 0 ≠ 0) :
    (constructBetaInverse R).isOk = true := by
  have h : ¬ (0 < R.rank ∧ zcoeff R.relation 0 = 0) := by
    intro hz
    exact hne hz.2
  rw [constructBetaInverse, dif_neg h]
  rfl

end FiniteAdelicCarrier.Executable
end Foundations
