import Foundations.FiniteAdelicCarrier.ReturnCarrier
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Tactic.Ring

/-! The first division by the defining polynomial of an exact return-carrier
history reads the top power-basis coordinate at each source state. -/

namespace Foundations.FiniteAdelicCarrier.Executable

open Polynomial

noncomputable section

/-- The canonical degree-bounded representative of an integer power-basis row. -/
def powerBasisPolynomial (R : ExactPowerBasisRing) (v : ZVector) : ℤ[X] :=
  ∑ i ∈ Finset.range R.rank, C (zcoeff v i) * X ^ i

theorem powerBasisPolynomial_coeff (R : ExactPowerBasisRing) (v : ZVector) (i : ℕ) :
    (powerBasisPolynomial R v).coeff i = if i < R.rank then zcoeff v i else 0 := by
  classical
  simp [powerBasisPolynomial]

/-- The displayed monic relation used by `betaMul`. -/
def powerBasisRelation (R : ExactPowerBasisRing) : ℤ[X] :=
  X ^ R.rank + powerBasisPolynomial R R.relation

theorem powerBasisRelation_coeff_rank (R : ExactPowerBasisRing) :
    (powerBasisRelation R).coeff R.rank = 1 := by
  simp [powerBasisRelation, coeff_X_pow, powerBasisPolynomial_coeff]

theorem powerBasisPolynomial_add (R : ExactPowerBasisRing) (v w : ZVector) :
    powerBasisPolynomial R (zadd R.rank v w) =
      powerBasisPolynomial R v + powerBasisPolynomial R w := by
  ext i
  simp only [coeff_add, powerBasisPolynomial_coeff]
  by_cases hi : i < R.rank
  · simp [hi, zcoeff_zadd_of_lt]
  · simp [hi]

/-- Companion reduction discards exactly one scalar carry. That scalar comes
from the source vector and is independent of the occurrence digit. -/
theorem powerBasisPolynomial_betaMul (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (v : ZVector) :
    X * powerBasisPolynomial R v = powerBasisPolynomial R (R.betaMul v) +
      C (zcoeff v (R.rank - 1)) * powerBasisRelation R := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hR)
  ext i
  simp only [powerBasisRelation, coeff_add, coeff_C_mul, coeff_X_pow,
    powerBasisPolynomial_coeff, hn, Nat.succ_sub_one]
  cases i with
  | zero =>
      have hi : 0 < R.rank := hR
      simp [R.zcoeff_betaMul_of_lt v 0 hi, hn]
  | succ i =>
      simp only [coeff_X_mul, powerBasisPolynomial_coeff, hn]
      rcases lt_trichotomy i n with hil | hie | hig
      · have hi : i + 1 < R.rank := by omega
        simp [hil, show i < n + 1 by omega, R.zcoeff_betaMul_of_lt v _ hi, hn,
          show i ≠ n by omega]
      · subst i
        simp
      · simp [show ¬ i < n + 1 by omega, show ¬ i + 1 < n + 1 by omega,
          show i ≠ n by omega]

/-- An ordered list of power-basis rows represents the coefficients in
powers of the displayed relation, starting with its ordinary defect row. -/
def jetPolynomial (R : ExactPowerBasisRing) : List ZVector → ℤ[X]
  | [] => 0
  | v :: vs => powerBasisPolynomial R v + powerBasisRelation R * jetPolynomial R vs

end

/-- An exact fixed-order update. The original digit enters the first row;
each later row receives the reduction carry from the preceding row. -/
def jetAdvance (R : ExactPowerBasisRing) (digit : ZVector) : List ZVector → List ZVector
  | [] => []
  | v :: vs => zadd R.rank (R.betaMul v) digit :: jetAdvance R [zcoeff v (R.rank - 1)] vs

noncomputable section

theorem powerBasisPolynomial_singleton (R : ExactPowerBasisRing) (hR : 0 < R.rank) (c : ℤ) :
    powerBasisPolynomial R [c] = C c := by
  ext i
  cases i with
  | zero => simp [powerBasisPolynomial_coeff, hR, zcoeff]
  | succ i =>
      rw [powerBasisPolynomial_coeff, coeff_C]
      simp [zcoeff]

/-- The integer-row update implements the formal affine operation modulo
one power of the relation per retained row. -/
theorem jetAdvance_spec (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (rows : List ZVector) (digit : ZVector) :
    powerBasisRelation R ^ rows.length ∣
      X * jetPolynomial R rows + powerBasisPolynomial R digit -
        jetPolynomial R (jetAdvance R digit rows) := by
  induction rows generalizing digit with
  | nil => simp
  | cons v vs ih =>
      obtain ⟨q, hq⟩ := ih [zcoeff v (R.rank - 1)]
      refine ⟨q, ?_⟩
      simp only [jetPolynomial, jetAdvance, powerBasisPolynomial_add, List.length_cons]
      have h : X * (powerBasisPolynomial R v + powerBasisRelation R * jetPolynomial R vs) +
          powerBasisPolynomial R digit -
          (powerBasisPolynomial R (R.betaMul v) + powerBasisPolynomial R digit +
            powerBasisRelation R * jetPolynomial R (jetAdvance R [zcoeff v (R.rank - 1)] vs)) =
          powerBasisRelation R * (X * jetPolynomial R vs +
            powerBasisPolynomial R [zcoeff v (R.rank - 1)] -
              jetPolynomial R (jetAdvance R [zcoeff v (R.rank - 1)] vs)) := by
        rw [powerBasisPolynomial_singleton R hR, mul_add, powerBasisPolynomial_betaMul R hR]
        ring
      rw [h, hq, pow_succ']
      ring

/-- Interpret a tape of bounded-width coefficient rows as a Horner word. -/
def formalTapeRun (R : ExactPowerBasisRing) : List ZVector → ℤ[X] → ℤ[X]
  | [], p => p
  | v :: vs, p => formalTapeRun R vs (X * p + powerBasisPolynomial R v)

theorem formalTapeRun_append (R : ExactPowerBasisRing) (xs ys : List ZVector) (p : ℤ[X]) :
    formalTapeRun R (xs ++ ys) p = formalTapeRun R ys (formalTapeRun R xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem formalTapeRun_add (R : ExactPowerBasisRing) (vs : List ZVector) (p q : ℤ[X]) :
    formalTapeRun R vs (p + q) = formalTapeRun R vs p + X ^ vs.length * q := by
  induction vs generalizing p q with
  | nil => simp [formalTapeRun]
  | cons v vs ih =>
      simp only [formalTapeRun, List.length_cons, pow_succ]
      have h : X * (p + q) + powerBasisPolynomial R v =
          (X * p + powerBasisPolynomial R v) + X * q := by ring
      rw [h, ih]
      ring

theorem formalTapeRun_zipSub (R : ExactPowerBasisRing) (xs ys : List ZVector)
    (hlen : xs.length = ys.length) (p q : ℤ[X]) :
    formalTapeRun R (List.zipWith (zsub R.rank) xs ys) (p - q) =
      formalTapeRun R xs p - formalTapeRun R ys q := by
  induction xs generalizing ys p q with
  | nil =>
      have hy : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      simp [hy, formalTapeRun]
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have ht : xs.length = ys.length := by simpa using hlen
          have hd : powerBasisPolynomial R (zsub R.rank x y) =
              powerBasisPolynomial R x - powerBasisPolynomial R y := by
            ext i
            simp only [coeff_sub, powerBasisPolynomial_coeff]
            by_cases hi : i < R.rank
            · have hc : zcoeff (zsub R.rank x y) i = zcoeff x i - zcoeff y i := by
                unfold zcoeff zsub
                rw [List.getD_eq_getElem _ 0 (by simp [hi])]
                simp [zcoeff]
              simp [hi, hc]
            · simp [hi]
          change formalTapeRun R (List.zipWith (zsub R.rank) xs ys)
            (X * (p - q) + powerBasisPolynomial R (zsub R.rank x y)) = _
          rw [hd]
          have h : X * (p - q) + (powerBasisPolynomial R x - powerBasisPolynomial R y) =
              (X * p + powerBasisPolynomial R x) - (X * q + powerBasisPolynomial R y) := by ring
          rw [h, ih _ ht]
          rfl

theorem formalTapeRun_coeff_zero (R : ExactPowerBasisRing) (vs : List ZVector)
    (p : ℤ[X]) (w : ℕ) (hRw : R.rank ≤ w)
    (hp : ∀ i, w ≤ i → p.coeff i = 0) (j : ℕ) (hj : w + vs.length ≤ j) :
    (formalTapeRun R vs p).coeff j = 0 := by
  induction vs generalizing p w with
  | nil => exact hp j (by simpa using hj)
  | cons v vs ih =>
      simp only [formalTapeRun]
      refine ih _ (w + 1) (by omega) ?_ (by simp only [List.length_cons] at hj; omega)
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
          simp [coeff_X_mul, hp i (by omega), powerBasisPolynomial_coeff,
            show ¬ i + 1 < R.rank by omega]

end

/-- A streaming zero test for a formal tape. Once the top coefficient
shifts out, no later input row can change it. -/
def formalTapeIsZero (rank : ℕ) : List ZVector → ZVector → Bool
  | [], v => znormalize rank v == zzero rank
  | u :: us, v => (zcoeff v (rank - 1) == 0) &&
      formalTapeIsZero rank us (zadd rank ((ExactPowerBasisRing.mk rank []).betaMul v) u)

/-- Read the discarded source coefficient directly from each indexed step. -/
def exactReturnCarryDigits {Phase Contact : Type*} (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) → ExactReturnCarrierState Phase Contact R → List ZVector
  | [], _ => []
  | e :: es, s => [zcoeff s.defect (R.rank - 1)] ::
      exactReturnCarryDigits R es (exactReturnCarrierAdvance R e s)

@[simp] theorem exactReturnCarryDigits_length {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (es : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R) :
    (exactReturnCarryDigits R es s).length = es.length := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [exactReturnCarryDigits, ih]

/-- Arithmetic check for a proposed equal-depth re-emission. The caller
supplies the four occurrence paths and the input seed. -/
def checkCarryReemission {Phase Contact : Type*} (R : ExactPowerBasisRing)
    (s : ExactReturnCarrierState Phase Contact R)
    (xs ys us vs : List (ExactReturnCarrierEdge Phase Contact R)) : Bool :=
  (xs.length == ys.length) && (xs.length == us.length) && (us.length == vs.length) &&
    formalTapeIsZero R.rank
      (List.zipWith (zsub R.rank)
        (List.zipWith (zsub R.rank) (us.map ExactReturnCarrierEdge.defectDigit)
          (vs.map ExactReturnCarrierEdge.defectDigit))
        (List.zipWith (zsub R.rank) (exactReturnCarryDigits R xs s) (exactReturnCarryDigits R ys s))) []

noncomputable section

/-- The streaming test decides formal equality, before evaluation at β.
Applied to the output digit difference minus the input carry at each step,
it checks a proposed synchronous re-emission. -/
theorem formalTapeIsZero_iff (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (vs : List ZVector) (v : ZVector) :
    formalTapeIsZero R.rank vs v = true ↔
      formalTapeRun R vs (powerBasisPolynomial R v) = 0 := by
  induction vs generalizing v with
  | nil =>
      simp only [formalTapeIsZero, beq_iff_eq, formalTapeRun]
      constructor
      · intro h
        ext i
        by_cases hi : i < R.rank
        · have hc := congrArg (fun row => zcoeff row i) h
          simpa [powerBasisPolynomial_coeff, hi] using hc
        · simp [powerBasisPolynomial_coeff, hi]
      · intro h
        apply zvector_ext_of_length_of_coeff (znormalize_length _ _) (zzero_length _)
        intro i hi
        have hc := congrArg (fun p : ℤ[X] => p.coeff i) h
        simpa [powerBasisPolynomial_coeff, hi] using hc
  | cons u us ih =>
      let S : ExactPowerBasisRing := ⟨R.rank, []⟩
      let w := zadd R.rank (S.betaMul v) u
      let c := zcoeff v (R.rank - 1)
      have hzero : powerBasisPolynomial S S.relation = 0 := by
        ext i
        simp [powerBasisPolynomial_coeff, S, zcoeff]
      have hstep : X * powerBasisPolynomial R v + powerBasisPolynomial R u =
          powerBasisPolynomial R w + X ^ R.rank * C c := by
        change X * powerBasisPolynomial S v + powerBasisPolynomial S u = _
        rw [powerBasisPolynomial_betaMul S hR]
        simp only [powerBasisRelation, hzero, add_zero]
        change _ = powerBasisPolynomial S (zadd S.rank (S.betaMul v) u) + _
        rw [powerBasisPolynomial_add]
        ring
      have hrun : formalTapeRun R (u :: us) (powerBasisPolynomial R v) =
          formalTapeRun R us (powerBasisPolynomial R w) + X ^ (R.rank + us.length) * C c := by
        rw [formalTapeRun, hstep, formalTapeRun_add, pow_add]
        ring
      have hlo : (formalTapeRun R us (powerBasisPolynomial R w)).coeff (R.rank + us.length) = 0 :=
        formalTapeRun_coeff_zero R us _ R.rank le_rfl
          (fun j hj => by simp [powerBasisPolynomial_coeff, not_lt.mpr hj]) _ le_rfl
      change ((c == 0) && formalTapeIsZero R.rank us w) = true ↔ _
      rw [Bool.and_eq_true, beq_iff_eq, ih, hrun]
      constructor
      · rintro ⟨hc, hrest⟩
        simp [hc, hrest]
      · intro h
        have hc := congrArg (fun p : ℤ[X] => p.coeff (R.rank + us.length)) h
        rw [coeff_add, hlo, mul_comm (X ^ _), coeff_C_mul_X_pow] at hc
        have hc0 : c = 0 := by simpa using hc
        exact ⟨hc0, by simpa [hc0] using h⟩

section Histories

variable {Phase Contact : Type*}

/-- The formal history uses the same exact digits as the carrier, with an
indeterminate in place of the evaluated companion action. -/
def formalReturnHistory (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) → ℤ[X] → ℤ[X] :=
  fun es => formalTapeRun R (es.map ExactReturnCarrierEdge.defectDigit)

theorem formalReturnHistory_cons (R : ExactPowerBasisRing)
    (e : ExactReturnCarrierEdge Phase Contact R) (es : List (ExactReturnCarrierEdge Phase Contact R)) (p : ℤ[X]) :
    formalReturnHistory R (e :: es) p =
      formalReturnHistory R es (X * p + powerBasisPolynomial R e.defectDigit) := rfl

/-- Horner polynomial of the reduction carries, in forward occurrence order. -/
def returnCarry (R : ExactPowerBasisRing) :
    List (ExactReturnCarrierEdge Phase Contact R) → ExactReturnCarrierState Phase Contact R → ℤ[X]
  | [], _ => 0
  | e :: es, s => X ^ es.length * C (zcoeff s.defect (R.rank - 1)) +
      returnCarry R es (exactReturnCarrierAdvance R e s)

theorem returnCarry_eq_formalTapeRun (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (es : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R) :
    returnCarry R es s = formalTapeRun R (exactReturnCarryDigits R es s) 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
      simp only [returnCarry, exactReturnCarryDigits, formalTapeRun, mul_zero,
        powerBasisPolynomial_singleton R hR, zero_add]
      have ht := formalTapeRun_add R (exactReturnCarryDigits R es (exactReturnCarrierAdvance R e s))
        0 (C (zcoeff s.defect (R.rank - 1)))
      simp only [zero_add, exactReturnCarryDigits_length] at ht
      rw [ht, ← ih]
      ring

theorem formalReturnHistory_add (R : ExactPowerBasisRing)
    (es : List (ExactReturnCarrierEdge Phase Contact R)) (P Q : ℤ[X]) :
    formalReturnHistory R es (P + Q) = formalReturnHistory R es P + X ^ es.length * Q := by
  simp [formalReturnHistory, formalTapeRun_add]

/-- Subtracting the evaluated terminal representative leaves the defining
polynomial times the carry history, exactly. -/
theorem formalReturnHistory_eq (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (es : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R) :
    formalReturnHistory R es (powerBasisPolynomial R s.defect) =
      powerBasisPolynomial R (exactReturnCarrierRun R es s).defect +
        powerBasisRelation R * returnCarry R es s := by
  induction es generalizing s with
  | nil => simp [formalReturnHistory, formalTapeRun, returnCarry]
  | cons e es ih =>
      simp only [formalReturnHistory_cons, returnCarry, exactReturnCarrierRun_cons]
      have h : X * powerBasisPolynomial R s.defect + powerBasisPolynomial R e.defectDigit =
          powerBasisPolynomial R (exactReturnCarrierAdvance R e s).defect +
            powerBasisRelation R * C (zcoeff s.defect (R.rank - 1)) := by
        rw [powerBasisPolynomial_betaMul R hR]
        simp only [exactReturnCarrierAdvance, powerBasisPolynomial_add]
        ring
      rw [h, formalReturnHistory_add, ih]
      ring

/-- For two paths with the same terminal defect, the first divided difference
is exactly the difference of their carry histories. -/
theorem formalReturnHistory_sub_of_same_defect (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R)
    (hend : (exactReturnCarrierRun R xs s).defect = (exactReturnCarrierRun R ys s).defect) :
    formalReturnHistory R xs (powerBasisPolynomial R s.defect) -
        formalReturnHistory R ys (powerBasisPolynomial R s.defect) =
      powerBasisRelation R * (returnCarry R xs s - returnCarry R ys s) := by
  rw [formalReturnHistory_eq R hR, formalReturnHistory_eq R hR, hend]
  ring

/-- After the common terminal defect gives the first relation factor, every
additional factor is a divisibility condition on the carry difference. -/
theorem relation_pow_dvd_history_sub_iff (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R)
    (hend : (exactReturnCarrierRun R xs s).defect = (exactReturnCarrierRun R ys s).defect)
    (k : ℕ) :
    powerBasisRelation R ^ (k + 1) ∣
      formalReturnHistory R xs (powerBasisPolynomial R s.defect) -
        formalReturnHistory R ys (powerBasisPolynomial R s.defect) ↔
    powerBasisRelation R ^ k ∣ returnCarry R xs s - returnCarry R ys s := by
  rw [formalReturnHistory_sub_of_same_defect R hR xs ys s hend, pow_succ']
  have hf : powerBasisRelation R ≠ 0 := by
    intro hz
    simpa [hz] using powerBasisRelation_coeff_rank R
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, mul_left_cancel₀ hf (by simpa only [mul_assoc] using hq)⟩
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, mul_assoc]⟩

theorem returnCarry_coeff_of_length_le (R : ExactPowerBasisRing)
    (es : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R)
    (i : ℕ) (hi : es.length ≤ i) : (returnCarry R es s).coeff i = 0 := by
  induction es generalizing s with
  | nil => simp [returnCarry]
  | cons e es ih =>
      have hne : i ≠ es.length := by simp only [List.length_cons] at hi; omega
      rw [returnCarry, coeff_add, mul_comm (X ^ es.length), coeff_C_mul_X_pow, if_neg hne,
        ih _ (by simp only [List.length_cons] at hi; omega), add_zero]

/-- The first carry of equal-length histories from the same seed cancels.
The remaining difference has degree at most the common length minus two. -/
theorem returnCarry_sub_natDegree_le (R : ExactPowerBasisRing)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R)
    (hlen : xs.length = ys.length) :
    (returnCarry R xs s - returnCarry R ys s).natDegree ≤ xs.length - 2 := by
  cases xs with
  | nil =>
      have hy : ys = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
      simp [hy, returnCarry]
  | cons e xs =>
      cases ys with
      | nil => simp at hlen
      | cons e' ys =>
          have ht : xs.length = ys.length := by simpa using hlen
          simp only [returnCarry, List.length_cons]
          rw [← ht, add_sub_add_left_eq_sub]
          refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
          have hxi : xs.length ≤ i := by omega
          rw [coeff_sub, returnCarry_coeff_of_length_le R xs _ i hxi,
            returnCarry_coeff_of_length_le R ys _ i (ht ▸ hxi), sub_self]

/-- Each additional relation factor costs at least one relation degree in
the length of a nonzero equal-length carry comparison. -/
theorem relation_pow_dvd_returnCarry_sub_length (R : ExactPowerBasisRing)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) (s : ExactReturnCarrierState Phase Contact R)
    (hlen : xs.length = ys.length)
    (hne : returnCarry R xs s - returnCarry R ys s ≠ 0)
    (k : ℕ) (hdiv : powerBasisRelation R ^ k ∣ returnCarry R xs s - returnCarry R ys s) :
    k * R.rank ≤ xs.length - 2 := by
  have hr : R.rank ≤ (powerBasisRelation R).natDegree :=
    le_natDegree_of_ne_zero (by rw [powerBasisRelation_coeff_rank]; norm_num)
  have hd : k * R.rank ≤ (powerBasisRelation R ^ k).natDegree := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left k hr
  exact hd.trans ((natDegree_le_of_dvd hdiv hne).trans (returnCarry_sub_natDegree_le R xs ys s hlen))

/-- The formal difference of two indexed histories at one seed. -/
def historyDifference (R : ExactPowerBasisRing)
    (s : ExactReturnCarrierState Phase Contact R)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) : ℤ[X] :=
  formalReturnHistory R xs (powerBasisPolynomial R s.defect) -
    formalReturnHistory R ys (powerBasisPolynomial R s.defect)

theorem formalReturnHistory_append (R : ExactPowerBasisRing)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R)) (p : ℤ[X]) :
    formalReturnHistory R (xs ++ ys) p = formalReturnHistory R ys (formalReturnHistory R xs p) := by
  simp only [formalReturnHistory, List.map_append, formalTapeRun_append]

/-- Exchanging equal-depth blocks around an identical spacer multiplies the
formal difference by an explicit cyclotomic factor. Path legality is supplied
by the return relation. The identity holds before evaluation at the Perron root. -/
theorem historyDifference_spacer_swap (R : ExactPowerBasisRing)
    (s : ExactReturnCarrierState Phase Contact R)
    (xs ys gap : List (ExactReturnCarrierEdge Phase Contact R)) (hlen : xs.length = ys.length) :
    historyDifference R s (xs ++ gap ++ ys) (ys ++ gap ++ xs) =
      (X ^ (gap.length + xs.length) - 1) * historyDifference R s xs ys := by
  have affine (es : List (ExactReturnCarrierEdge Phase Contact R)) (p : ℤ[X]) :
      formalReturnHistory R es p = formalReturnHistory R es 0 + X ^ es.length * p := by
    simpa only [zero_add] using formalReturnHistory_add R es 0 p
  let init := powerBasisPolynomial R s.defect
  change formalReturnHistory R (xs ++ gap ++ ys) init -
      formalReturnHistory R (ys ++ gap ++ xs) init =
    (X ^ (gap.length + xs.length) - 1) * (formalReturnHistory R xs init - formalReturnHistory R ys init)
  simp only [formalReturnHistory_append, pow_add]
  rw [affine ys (formalReturnHistory R gap (formalReturnHistory R xs init)),
    affine xs (formalReturnHistory R gap (formalReturnHistory R ys init)),
    affine gap (formalReturnHistory R xs init), affine gap (formalReturnHistory R ys init),
    affine xs init, affine ys init, hlen]
  ring

/-- At each stage concatenate the two return words in opposite orders.
The first occurrence of each nonempty word survives every stage. -/
def returnSwapTower {E : Type*} (xs ys : List E) : ℕ → List E × List E
  | 0 => (xs, ys)
  | m + 1 =>
      let pair := returnSwapTower xs ys m
      (pair.1 ++ pair.2, pair.2 ++ pair.1)

/-- The polynomial factor contributed at each stage uses the actual
length of one return word at the preceding stage. -/
def returnSwapFactor (d : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => (X ^ (2 ^ m * d) - 1) * returnSwapFactor d m

/-- The ordered occurrence probe records the first mark in the constant
coefficient. Its coefficients are exact, with values in the same ring as
the weight of an occurrence. -/
def markedReturnPolynomial {A E : Type*} [CommRing A] (weight : E → A) :
    List E → A[X]
  | [] => 0
  | e :: es => C (weight e) + X * markedReturnPolynomial weight es

theorem markedReturnPolynomial_append {A E : Type*} [CommRing A] (weight : E → A)
    (u v : List E) :
    markedReturnPolynomial weight (u ++ v) =
      markedReturnPolynomial weight u + X ^ u.length * markedReturnPolynomial weight v := by
  induction u with
  | nil => simp [markedReturnPolynomial]
  | cons e u ih =>
      simp only [List.cons_append, markedReturnPolynomial, ih, List.length_cons, pow_succ]
      ring

theorem markedReturnPolynomial_constant {A E : Type*} [CommRing A] (weight : E → A)
    (u : List E) : (markedReturnPolynomial weight u).coeff 0 =
      (u.head?.map weight).getD 0 := by
  cases u <;> simp [markedReturnPolynomial]

/-- The same exchange gain holds on an occurrence-weighted polynomial.
A single probe on the first index can keep the primitive polynomial
nonzero even when its unmarked defect history is zero. -/
theorem markedReturnPolynomial_swapTower {E : Type*} (weight : E → ℤ)
    (xs ys : List E) (hlen : xs.length = ys.length) (m : ℕ) :
    let words := returnSwapTower xs ys m
    words.1.length = 2 ^ m * xs.length ∧ words.2.length = 2 ^ m * xs.length ∧
      markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2 =
        (-1) ^ m * returnSwapFactor xs.length m *
          (markedReturnPolynomial weight xs - markedReturnPolynomial weight ys) := by
  induction m with
  | zero => simp [returnSwapTower, hlen, returnSwapFactor]
  | succ m ih =>
      let u := (returnSwapTower xs ys m).1
      let v := (returnSwapTower xs ys m).2
      obtain ⟨hu, hv, hp⟩ := ih
      change u.length = _ at hu
      change v.length = _ at hv
      change markedReturnPolynomial weight u - markedReturnPolynomial weight v = _ at hp
      change (u ++ v).length = 2 ^ (m + 1) * xs.length ∧
        (v ++ u).length = 2 ^ (m + 1) * xs.length ∧
        markedReturnPolynomial weight (u ++ v) - markedReturnPolynomial weight (v ++ u) =
          (-1) ^ (m + 1) * returnSwapFactor xs.length (m + 1) *
            (markedReturnPolynomial weight xs - markedReturnPolynomial weight ys)
      have hd : 2 ^ m * xs.length + 2 ^ m * xs.length = 2 ^ (m + 1) * xs.length := by
        rw [pow_succ]
        ring
      refine ⟨by rw [List.length_append, hu, hv, hd], by rw [List.length_append, hv, hu, hd], ?_⟩
      rw [markedReturnPolynomial_append, markedReturnPolynomial_append, hu, hv,
        show ∀ (a b c : ℤ[X]), (a + c * b) - (b + c * a) = (1 - c) * (a - b) from
          fun a b c => by ring, hp, returnSwapFactor, pow_succ (-1) m]
      ring

/-- An index that really distinguishes the two first occurrences gives
a nonzero primitive polynomial before any local specialization. -/
theorem markedReturnPolynomial_ne_of_first {E : Type*} (weight : E → ℤ)
    (xs ys : List E) (h : (xs.head?.map weight).getD 0 ≠ (ys.head?.map weight).getD 0) :
    markedReturnPolynomial weight xs - markedReturnPolynomial weight ys ≠ 0 := by
  intro hh
  have he := congrArg (fun p : ℤ[X] => p.coeff 0) hh
  rw [coeff_sub, coeff_zero, markedReturnPolynomial_constant, markedReturnPolynomial_constant] at he
  exact h (sub_eq_zero.mp he)

private theorem admissible_append_iff [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing) (u v : List (ExactReturnCarrierEdge Phase Contact R))
    (t : ExactReturnCarrierState Phase Contact R) :
    ExactReturnCarrierAdmissible R (u ++ v) t ↔
      ExactReturnCarrierAdmissible R u t ∧
        ExactReturnCarrierAdmissible R v (exactReturnCarrierRun R u t) := by
  induction u generalizing t with
  | nil => simp [ExactReturnCarrierAdmissible]
  | cons e u ih => simp [ExactReturnCarrierAdmissible, ih, and_assoc]

/-- Iterated exchange gives an exact all-stage factorization on admissible
return words, with the original first edges retained on both sides. -/
theorem historyDifference_swapTower [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R))
    (hxs : ExactReturnCarrierAdmissible R xs s) (hys : ExactReturnCarrierAdmissible R ys s)
    (hx : exactReturnCarrierRun R xs s = s) (hy : exactReturnCarrierRun R ys s = s)
    (hlen : xs.length = ys.length) (hpos : 0 < xs.length) (m : ℕ) :
    let words := returnSwapTower xs ys m
    ExactReturnCarrierAdmissible R words.1 s ∧ ExactReturnCarrierAdmissible R words.2 s ∧
      exactReturnCarrierRun R words.1 s = s ∧ exactReturnCarrierRun R words.2 s = s ∧
      words.1.length = 2 ^ m * xs.length ∧ words.2.length = 2 ^ m * xs.length ∧
      words.1.head? = xs.head? ∧ words.2.head? = ys.head? ∧
      historyDifference R s words.1 words.2 =
        returnSwapFactor xs.length m * historyDifference R s xs ys := by
  induction m with
  | zero => exact ⟨hxs, hys, hx, hy, by simp [returnSwapTower],
      by simpa [returnSwapTower] using hlen.symm, rfl, rfl, by simp [returnSwapTower, returnSwapFactor]⟩
  | succ m ih =>
      let u := (returnSwapTower xs ys m).1
      let v := (returnSwapTower xs ys m).2
      obtain ⟨hu, hv, hur, hvr, hul, hvl, huh, hvh, hdiff⟩ := ih
      change ExactReturnCarrierAdmissible R (u ++ v) s ∧
        ExactReturnCarrierAdmissible R (v ++ u) s ∧
        exactReturnCarrierRun R (u ++ v) s = s ∧ exactReturnCarrierRun R (v ++ u) s = s ∧
        (u ++ v).length = 2 ^ (m + 1) * xs.length ∧
        (v ++ u).length = 2 ^ (m + 1) * xs.length ∧
        (u ++ v).head? = xs.head? ∧ (v ++ u).head? = ys.head? ∧
        historyDifference R s (u ++ v) (v ++ u) =
          returnSwapFactor xs.length (m + 1) * historyDifference R s xs ys
      change u.length = _ at hul
      change v.length = _ at hvl
      have hu0 : u ≠ [] := List.ne_nil_of_length_pos (by rw [hul]; positivity)
      have hv0 : v ≠ [] := List.ne_nil_of_length_pos (by rw [hvl]; positivity)
      have hlength : 2 ^ m * xs.length + 2 ^ m * xs.length = 2 ^ (m + 1) * xs.length := by
        rw [pow_succ]
        ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [admissible_append_iff, hur]
        exact ⟨hu, hv⟩
      · rw [admissible_append_iff, hvr]
        exact ⟨hv, hu⟩
      · rw [exactReturnCarrierRun_append, hur, hvr]
      · rw [exactReturnCarrierRun_append, hvr, hur]
      · rw [List.length_append, hul, hvl, hlength]
      · rw [List.length_append, hul, hvl, hlength]
      · rw [List.head?_append_of_ne_nil _ hu0]
        exact huh
      · rw [List.head?_append_of_ne_nil _ hv0]
        exact hvh
      · have h := historyDifference_spacer_swap R s u v [] (hul.trans hvl.symm)
        rw [List.append_nil, List.append_nil, List.length_nil, zero_add, hul] at h
        change historyDifference R s u v = _ at hdiff
        rw [h, hdiff, returnSwapFactor, mul_assoc]

/-- A single residue condition supplies a new ideal factor at every
exchange stage. The same coefficient ring and ideal work at all stages. -/
theorem returnSwapFactor_eval_mem_pow {A : Type*} [CommRing A]
    (I : Ideal A) (β : A) (d : ℕ) (hβ : β ^ d - 1 ∈ I) (m : ℕ) :
    (returnSwapFactor d m).eval₂ (Int.castRingHom A) β ∈ I ^ m := by
  induction m with
  | zero => simp [returnSwapFactor]
  | succ m ih =>
      have hstep : β ^ (2 ^ m * d) - 1 ∈ I := by
        rw [mul_comm, pow_mul]
        obtain ⟨a, ha⟩ := pow_one_sub_dvd_pow_mul_sub_one β d (2 ^ m)
        have hdiv : (β ^ d) ^ (2 ^ m) - 1 = (β ^ d - 1) * a := by
          simpa [pow_mul] using ha
        rw [hdiv]
        exact I.mul_mem_right _ hβ
      rw [returnSwapFactor, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, pow_succ']
      exact Ideal.mul_mem_mul hstep ih

/-- At a local place of odd residue characteristic, the dyadic tower
spends exactly one copy of the original return factor per stage. All
additional geometric sums are units in the local ring. -/
theorem returnSwapFactor_eval_associated_pow {A : Type*} [CommRing A] [IsLocalRing A]
    (β : A) (d : ℕ) (htwo : IsUnit (2 : A))
    (hβ : β ^ d - 1 ∈ IsLocalRing.maximalIdeal A) (m : ℕ) :
    Associated ((returnSwapFactor d m).eval₂ (Int.castRingHom A) β) ((β ^ d - 1) ^ m) := by
  have stages (k : ℕ) :
      Associated (β ^ (2 ^ k * d) - 1) (β ^ d - 1) ∧
      β ^ (2 ^ k * d) - 1 ∈ IsLocalRing.maximalIdeal A := by
    induction k with
    | zero =>
        simp only [pow_zero, one_mul]
        exact ⟨Associated.refl _, hβ⟩
    | succ k ih =>
        let x := β ^ (2 ^ k * d)
        have hnext : β ^ (2 ^ (k + 1) * d) - 1 = (x - 1) * (x + 1) := by
          rw [show 2 ^ (k + 1) * d = (2 ^ k * d) * 2 by rw [pow_succ]; ring, pow_mul]
          change x ^ 2 - 1 = _
          ring
        have hnonunit : -(x - 1) ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.maximalIdeal A).neg_mem ih.2
        have hadd : IsUnit ((x + 1) + -(x - 1)) := by
          rwa [show (x + 1) + -(x - 1) = 2 by ring]
        have hu : IsUnit (x + 1) := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hadd).resolve_right
          ((IsLocalRing.mem_maximalIdeal _).mp hnonunit)
        obtain ⟨u, hu⟩ := hu
        rw [hnext]
        exact ⟨(show Associated (x - 1) ((x - 1) * (x + 1)) from
          ⟨u, by rw [hu]⟩).symm.trans ih.1, (IsLocalRing.maximalIdeal A).mul_mem_right _ ih.2⟩
  induction m with
  | zero => simp [returnSwapFactor]
  | succ m ih =>
      rw [returnSwapFactor, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, pow_succ']
      exact (stages m).1.mul_mul ih

/-- A zero tower factor at a residue point forces that point to be a
root of unity of order dividing the final length. -/
theorem returnSwapFactor_pow_eq_one_of_eval_zero {A : Type*} [CommRing A] [IsDomain A]
    (b : A) (d m : ℕ) (h : (returnSwapFactor d m).eval₂ (Int.castRingHom A) b = 0) :
    b ^ (2 ^ m * d) = 1 := by
  induction m with
  | zero => simp [returnSwapFactor] at h
  | succ m ih =>
      rw [returnSwapFactor, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] at h
      have hnow : b ^ (2 ^ m * d) = 1 := (mul_eq_zero.mp h).elim sub_eq_zero.mp ih
      rw [show 2 ^ (m + 1) * d = (2 ^ m * d) * 2 by rw [pow_succ]; ring, pow_mul, hnow, one_pow]

/-- At an expanding real root, the native tower factor is strictly
positive. Dividing it out recovers the same primitive value exactly. -/
theorem returnSwapFactor_eval_pos (β : ℝ) (hβ : 1 < β) (d : ℕ) (hd : 0 < d) (m : ℕ) :
    0 < (returnSwapFactor d m).eval₂ (Int.castRingHom ℝ) β := by
  induction m with
  | zero => simp [returnSwapFactor]
  | succ m ih =>
      have hn : 0 < 2 ^ m * d := Nat.mul_pos (by positivity) hd
      rw [returnSwapFactor, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      exact mul_pos (sub_pos.mpr (one_lt_pow₀ hβ hn.ne')) ih

/-- For first-return words with a mark occurring only at the beginning
of the first word, every exchange stage recovers the same primitive
algebraic value. The order of divisibility of the raw numerator is
controlled by the factored exchange contribution. -/
theorem markedReturnPolynomial_firstReturn_exchange {E : Type*} (weight : E → ℤ)
    (u v : List E) (hu : markedReturnPolynomial weight u = 1)
    (hv : markedReturnPolynomial weight v = 0) (m : ℕ) :
    let words := returnSwapTower (u ++ v) (v ++ u) m
    markedReturnPolynomial weight words.1 - markedReturnPolynomial weight words.2 =
      (-1) ^ m * returnSwapFactor (u.length + v.length) m * (1 - X ^ v.length) := by
  have hlen : (u ++ v).length = (v ++ u).length := by
    simp [Nat.add_comm]
  have hp := (markedReturnPolynomial_swapTower weight (u ++ v) (v ++ u) hlen m).2.2
  simpa only [List.length_append, markedReturnPolynomial_append, hu, hv, mul_zero, add_zero,
    mul_one, zero_add] using hp

/-- A finite quotient at which the expansion is a unit determines a
spacer requiring only repetitions of an already certified loop. The
swapped histories factor through the same carry with zero evaluation in
that quotient. This operates on the actual edge words. -/
theorem historyDifference_spacer_swap_at_precision {A : Type*} [CommRing A]
    [Fintype Aˣ] [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R))
    (hxs : ExactReturnCarrierAdmissible R xs s) (hys : ExactReturnCarrierAdmissible R ys s)
    (hx : exactReturnCarrierRun R xs s = s) (hy : exactReturnCarrierRun R ys s = s)
    (hlen : xs.length = ys.length) (β : Aˣ) (j : ℕ) (carry : ℤ[X])
    (hcarry : historyDifference R s xs ys = powerBasisRelation R ^ j * carry) :
    ∃ gap : List (ExactReturnCarrierEdge Phase Contact R),
      ExactReturnCarrierAdmissible R (xs ++ gap ++ ys) s ∧
      ExactReturnCarrierAdmissible R (ys ++ gap ++ xs) s ∧
      exactReturnCarrierRun R (xs ++ gap ++ ys) s = s ∧
      exactReturnCarrierRun R (ys ++ gap ++ xs) s = s ∧
      ∃ carry' : ℤ[X],
        historyDifference R s (xs ++ gap ++ ys) (ys ++ gap ++ xs) =
          powerBasisRelation R ^ j * carry' ∧
        carry'.eval₂ (Int.castRingHom A) (β : A) = 0 ∧
        (0 < xs.length → carry ≠ 0 → carry' ≠ 0) := by
  let gapN : ℕ → List (ExactReturnCarrierEdge Phase Contact R) :=
    fun n => (List.replicate n xs).flatten
  have hgap (n : ℕ) : ExactReturnCarrierAdmissible R (gapN n) s ∧
      exactReturnCarrierRun R (gapN n) s = s ∧ (gapN n).length = n * xs.length := by
    induction n with
    | zero => simp [gapN, ExactReturnCarrierAdmissible]
    | succ n ih =>
      change ExactReturnCarrierAdmissible R (xs ++ gapN n) s ∧
        exactReturnCarrierRun R (xs ++ gapN n) s = s ∧ (xs ++ gapN n).length = (n + 1) * xs.length
      rw [admissible_append_iff, exactReturnCarrierRun_append, hx, List.length_append, ih.2.2, Nat.add_mul, one_mul,
        Nat.add_comm xs.length]
      exact ⟨⟨hxs, ih.1⟩, ih.2.1, rfl⟩
  let n := Fintype.card Aˣ
  have hn : 0 < n := Fintype.card_pos
  let gap := gapN (n - 1)
  obtain ⟨hg, hgret, hglen⟩ := hgap (n - 1)
  refine ⟨gap, ?_, ?_, ?_, ?_, (X ^ (gap.length + xs.length) - 1) * carry, ?_, ?_, ?_⟩
  · rw [admissible_append_iff, admissible_append_iff, exactReturnCarrierRun_append, hx, hgret]
    exact ⟨⟨hxs, hg⟩, hys⟩
  · rw [admissible_append_iff, admissible_append_iff, exactReturnCarrierRun_append, hy, hgret]
    exact ⟨⟨hys, hg⟩, hxs⟩
  · rw [exactReturnCarrierRun_append, exactReturnCarrierRun_append, hx, hgret, hy]
  · rw [exactReturnCarrierRun_append, exactReturnCarrierRun_append, hy, hgret, hx]
  · rw [historyDifference_spacer_swap R s xs ys gap hlen, hcarry]
    ring
  · have hexp : gap.length + xs.length = n * xs.length := by
      change (gapN (n - 1)).length + xs.length = n * xs.length
      rw [hglen, ← Nat.add_one_mul, Nat.sub_add_cancel hn]
    have hpow : (β : A) ^ n = 1 := by
      have hu : β ^ n = 1 := pow_card_eq_one (x := β)
      rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rw [eval₂_mul, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hexp, pow_mul, hpow,
      one_pow, sub_self, zero_mul]
  · intro hlenpos hne
    apply mul_ne_zero _ hne
    have hdeg : gap.length + xs.length ≠ 0 := by omega
    intro hz
    have h := congrArg (fun f : ℤ[X] => f.coeff (gap.length + xs.length)) hz
    simp only [coeff_sub, coeff_X_pow, coeff_one, if_neg hdeg, sub_zero,
      coeff_zero] at h
    exact one_ne_zero h

/-- With certified equal depths, the arithmetic check is equivalent to
exact polynomial re-emission. Legality and terminal ownership are checked
by the return-carrier relation on the supplied paths. -/
theorem checkCarryReemission_iff (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (s t : ExactReturnCarrierState Phase Contact R)
    (xs ys us vs : List (ExactReturnCarrierEdge Phase Contact R))
    (hxy : xs.length = ys.length) (hxu : xs.length = us.length) (huv : us.length = vs.length) :
    checkCarryReemission R s xs ys us vs = true ↔
      historyDifference R t us vs = returnCarry R xs s - returnCarry R ys s := by
  have hp : powerBasisPolynomial R [] = 0 := by
    ext i
    simp [powerBasisPolynomial_coeff, zcoeff]
  have hyv : ys.length = vs.length := hxy.symm.trans (hxu.trans huv)
  have h1 : (xs.length == ys.length) = true := beq_iff_eq.mpr hxy
  have h2 : (xs.length == us.length) = true := beq_iff_eq.mpr hxu
  have h3 : (us.length == vs.length) = true := beq_iff_eq.mpr huv
  simp only [checkCarryReemission, h1, h2, h3, Bool.true_and]
  rw [formalTapeIsZero_iff R hR, hp]
  let out := List.zipWith (zsub R.rank) (us.map ExactReturnCarrierEdge.defectDigit)
    (vs.map ExactReturnCarrierEdge.defectDigit)
  let carries := List.zipWith (zsub R.rank) (exactReturnCarryDigits R xs s) (exactReturnCarryDigits R ys s)
  have hlen : out.length = carries.length := by
    simp [out, carries, List.length_zipWith, hxy, huv, hyv]
  have hmain := formalTapeRun_zipSub R out carries hlen 0 0
  rw [sub_self] at hmain
  change formalTapeRun R (List.zipWith (zsub R.rank) out carries) 0 = 0 ↔ _
  rw [hmain, sub_eq_zero]
  have hout := formalTapeRun_zipSub R (us.map ExactReturnCarrierEdge.defectDigit)
    (vs.map ExactReturnCarrierEdge.defectDigit) (by simpa using huv)
    (powerBasisPolynomial R t.defect) (powerBasisPolynomial R t.defect)
  rw [sub_self] at hout
  change formalTapeRun R out 0 = historyDifference R t us vs at hout
  have hcarry := formalTapeRun_zipSub R (exactReturnCarryDigits R xs s) (exactReturnCarryDigits R ys s)
    (by simpa using hxy) 0 0
  rw [sub_self, ← returnCarry_eq_formalTapeRun R hR, ← returnCarry_eq_formalTapeRun R hR] at hcarry
  change formalTapeRun R carries 0 = _ at hcarry
  rw [hout, hcarry]

/-- A re-emission rule on a source's chosen family of comparisons is enough
for descent. `owned` may retain the source, occurrence indices, phase and
return witnesses; the rule must produce a new comparison in that same family. -/
theorem historyDifference_eq_zero_of_carry_reemission (R : ExactPowerBasisRing) (hR : 0 < R.rank)
    (owned : ExactReturnCarrierState Phase Contact R →
      List (ExactReturnCarrierEdge Phase Contact R) →
      List (ExactReturnCarrierEdge Phase Contact R) → Prop)
    (terminal : ∀ s xs ys, owned s xs ys →
      (exactReturnCarrierRun R xs s).defect = (exactReturnCarrierRun R ys s).defect)
    (reemits : ∀ s xs ys, owned s xs ys → historyDifference R s xs ys ≠ 0 →
      ∃ t us vs, owned t us vs ∧
        historyDifference R t us vs = returnCarry R xs s - returnCarry R ys s) :
    ∀ s xs ys, owned s xs ys → historyDifference R s xs ys = 0 := by
  have hf : powerBasisRelation R ≠ 0 := by
    intro hz
    have hc := powerBasisRelation_coeff_rank R
    rw [hz, coeff_zero] at hc
    norm_num at hc
  have hfdeg : 0 < (powerBasisRelation R).natDegree :=
    hR.trans_le (le_natDegree_of_ne_zero (by rw [powerBasisRelation_coeff_rank]; norm_num))
  have descend (n : ℕ) : ∀ s xs ys, owned s xs ys →
      (historyDifference R s xs ys).natDegree = n → historyDifference R s xs ys = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro s xs ys hs hn
        by_contra hne
        obtain ⟨t, us, vs, ht, hcarry⟩ := reemits s xs ys hs hne
        have hfactor : historyDifference R s xs ys =
            powerBasisRelation R * historyDifference R t us vs := by
          rw [hcarry]
          exact formalReturnHistory_sub_of_same_defect R hR xs ys s (terminal s xs ys hs)
        have htarget : historyDifference R t us vs ≠ 0 := by
          intro hz
          exact hne (by simp [hfactor, hz])
        have hlt : (historyDifference R t us vs).natDegree < n := by
          rw [← hn, hfactor, natDegree_mul hf htarget]
          omega
        exact htarget (ih _ hlt t us vs ht rfl)
  intro s xs ys hs
  exact descend _ s xs ys hs rfl

end Histories

/-! The integral comparison across spacer choices. -/

/-- The sum of the ideals generated by two consecutive spacer readings
is exactly the ideal generated by the one-block reading. This works
before evaluation and does not require the expansion to be a unit. -/
theorem consecutive_spacer_content {A : Type*} [CommRing A] (z carry : A) (n : ℕ) :
    Ideal.span ({(z ^ (n + 1) - 1) * carry, (z ^ (n + 2) - 1) * carry} : Set A) =
      Ideal.span ({(z - 1) * carry} : Set A) := by
  have hdiv (m : ℕ) : z - 1 ∣ z ^ m - 1 := by
    simpa using (pow_one_sub_dvd_pow_mul_sub_one z 1 m)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.1 hx with rfl | hx
    · exact Ideal.mem_span_singleton.mpr (mul_dvd_mul (hdiv _) (dvd_refl carry))
    · rw [Set.mem_singleton_iff] at hx
      subst x
      exact Ideal.mem_span_singleton.mpr (mul_dvd_mul (hdiv _) (dvd_refl carry))
  · rw [Ideal.span_singleton_le_iff_mem]
    refine Ideal.mem_span_pair.mpr ⟨-z, 1, ?_⟩
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring

/-- Congruence in the formal variables propagates through the entire
integral kernel and a common correction, coefficient by coefficient. The
torsion points used to construct `F` need not change. -/
theorem corrected_formal_shift_congruence {A S T : Type*} [CommRing A] [Finite S]
    (I : Ideal A) (δ : A) (hδ : δ ∈ I)
    (a b : S → MvPowerSeries T A)
    (ha : ∀ i, (a i).constantCoeff = 0) (hb : ∀ i, (b i).constantCoeff = 0)
    (F : MvPowerSeries S A) (U : MvPowerSeries T A) (k : T →₀ ℕ) :
    ((F.subst (fun i => a i + MvPowerSeries.C δ * b i) * U).coeff k -
      (F.subst a * U).coeff k) ∈ I := by
  let red := Ideal.Quotient.mk I
  have ha' := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  have hab : MvPowerSeries.HasSubst (fun i => a i + MvPowerSeries.C δ * b i) := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    simp [ha, hb]
  have hre : red δ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hδ
  have hmaps : (fun i => (a i + MvPowerSeries.C δ * b i).map red) =
      fun i => (a i).map red := by
    funext i
    simp [map_add, map_mul, hre]
  have hsub : (F.subst (fun i => a i + MvPowerSeries.C δ * b i)).map red =
      (F.subst a).map red := by
    rw [MvPowerSeries.map_subst hab, MvPowerSeries.map_subst ha', hmaps]
  have hmult := congrArg (fun G : MvPowerSeries T (A ⧸ I) => (G * U.map red).coeff k) hsub
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  simpa only [← map_mul, MvPowerSeries.coeff_map] using hmult

/-- Realize the formal congruence by the native return paths at a chosen
finite precision. One legal spacer works for every coefficient of every
fixed integral kernel in these coordinates. -/
theorem return_spacer_corrected_kernel_congruence
    {Phase Contact A S T : Type*} [CommRing A] [Finite S]
    [DecidableEq Phase] [DecidableEq Contact]
    (R : ExactPowerBasisRing) (s : ExactReturnCarrierState Phase Contact R)
    (xs ys : List (ExactReturnCarrierEdge Phase Contact R))
    (hxs : ExactReturnCarrierAdmissible R xs s) (hys : ExactReturnCarrierAdmissible R ys s)
    (hx : exactReturnCarrierRun R xs s = s) (hy : exactReturnCarrierRun R ys s = s)
    (hlen : xs.length = ys.length) (I : Ideal A) [Fintype (A ⧸ I)ˣ]
    (β : A) (unit : (A ⧸ I)ˣ) (hunit : (unit : A ⧸ I) = Ideal.Quotient.mk I β)
    (j : ℕ) (carry : ℤ[X])
    (hcarry : historyDifference R s xs ys = powerBasisRelation R ^ j * carry) :
    ∃ gap : List (ExactReturnCarrierEdge Phase Contact R), ∃ carry' : ℤ[X],
      ExactReturnCarrierAdmissible R (xs ++ gap ++ ys) s ∧
      ExactReturnCarrierAdmissible R (ys ++ gap ++ xs) s ∧
      exactReturnCarrierRun R (xs ++ gap ++ ys) s = s ∧
      exactReturnCarrierRun R (ys ++ gap ++ xs) s = s ∧
      historyDifference R s (xs ++ gap ++ ys) (ys ++ gap ++ xs) = powerBasisRelation R ^ j * carry' ∧
      ∀ (a b : S → MvPowerSeries T A), (∀ i, (a i).constantCoeff = 0) → (∀ i, (b i).constantCoeff = 0) →
        ∀ (F : MvPowerSeries S A) (U : MvPowerSeries T A) (k : T →₀ ℕ),
          ((F.subst (fun i => a i + MvPowerSeries.C (carry'.eval₂ (Int.castRingHom A) β) * b i) * U).coeff k -
            (F.subst a * U).coeff k) ∈ I := by
  obtain ⟨gap, hleft, hright, hretL, hretR, carry', hdiff, hzero, _⟩ :=
    historyDifference_spacer_swap_at_precision R s xs ys hxs hys hx hy hlen unit j carry hcarry
  have hn : carry'.eval₂ (Int.castRingHom A) β ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [Polynomial.hom_eval₂, ← hunit]
    have hmap : (Ideal.Quotient.mk I).comp (Int.castRingHom A) = Int.castRingHom (A ⧸ I) :=
      Subsingleton.elim _ _
    rw [hmap, hzero]
  exact ⟨gap, carry', hleft, hright, hretL, hretR, hdiff,
    corrected_formal_shift_congruence I _ hn⟩

/-- If the same period value has two integral presentations with return
denominators `β^m - 1` and `β^n - 1`, their gcd length already clears its
denominator. This is valid for any subring containing `β`, including when
`β` is a nonunit. -/
theorem powSubOne_gcd_mul_mem {K : Type*} [CommRing K] (O : Subring K)
    {β x : K} (hβ : β ∈ O) (m n : ℕ)
    (hm : (β ^ m - 1) * x ∈ O) (hn : (β ^ n - 1) * x ∈ O) :
    (β ^ Nat.gcd m n - 1) * x ∈ O := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
      by_cases hm0 : m = 0
      · simpa [hm0] using hn
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
      obtain ⟨c, hc⟩ := pow_one_sub_dvd_pow_mul_sub_one (⟨β, hβ⟩ : O) m (n / m)
      have hcK : β ^ (m * (n / m)) - 1 = (β ^ m - 1) * (c : K) := by
        simpa using congrArg (fun t : O => (t : K)) hc
      have hsplit : β ^ n - 1 = (β ^ (n % m) - 1) + β ^ (n % m) * ((β ^ m - 1) * (c : K)) := by
        have hsum := Nat.mod_add_div n m
        conv_lhs => rw [← hsum, pow_add]
        rw [← hcK]
        ring
      have hd : β ^ (n % m) * (c : K) * ((β ^ m - 1) * x) ∈ O :=
        O.mul_mem (O.mul_mem (O.pow_mem hβ _) c.property) hm
      have hr : (β ^ (n % m) - 1) * x ∈ O := by
        have h := O.sub_mem hn hd
        rwa [hsplit, add_mul, show β ^ (n % m) * ((β ^ m - 1) * (c : K)) * x =
          β ^ (n % m) * (c : K) * ((β ^ m - 1) * x) by ring, add_sub_cancel_right] at h
      rw [Nat.gcd_rec]
      exact ih _ (Nat.mod_lt n hmpos) m hr hm

end

end Foundations.FiniteAdelicCarrier.Executable
