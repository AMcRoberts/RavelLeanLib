import Implementation.Substitutions.SourceTileRadius
import Implementation.Substitutions.SourceNeighborBox
import Implementation.Substitutions.SourceQuotientPruning
import Foundations.Substitutions.NeighborSearch
import Foundations.Substitutions.Geometry.NeighborGraph

/-!
# From the executable neighbor check to a `NeighborCertificate` of the Parry tiling
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pA_val_mulβ (p : ParrySourceParam) (q : PQ p) :
    ((pA p q : PQ p) : QCoordinateState p.1.length) = mulβ p.1 q.val := by
  rw [pA_val, ← rationalBetaMul_eq_ratAct]
  exact (mulβ_eq_rationalBetaMul p.1 q.val).symm

theorem rel0_ne_rat (p : ParrySourceParam) : ((p.1.getD 0 0 : ℤ) : ℚ) ≠ 0 := by
  exact_mod_cast p.rel0_ne

theorem pA_symm_val (p : ParrySourceParam) (q : PQ p) :
    (((pA p).symm q : PQ p) : QCoordinateState p.1.length) = invβ p.1 q.val := by
  have h := pA_val_mulβ p ((pA p).symm q)
  rw [AddEquiv.apply_symm_apply] at h
  rw [h, invβ_mulβ p.1 (rel0_ne_rat p)]

/-- The certified sign oracle of a Parry source. -/
def pO (p : ParrySourceParam) : SignOracle p.1 := certOracle p.certificate p.checked p.law

theorem pO_correct (p : ParrySourceParam) : (pO p).Correct p.domain :=
  certOracle_correct p.certificate p.checked p.law p.domain

theorem pP_pos (p : ParrySourceParam) : 0 < realEvaluation p.domain.β (principalRight p.domain) := by
  rw [principalRight_eval_beta]
  exact GreedyMethod.principal_derivative_pos p.1 p.law p.domain

theorem absLeTest_sound (p : ParrySourceParam) (x : QV p.1) (c : ℚ)
    (h : absLeTest (pO p) x c = true) :
    |qeval p.domain.β x| ≤ (c : ℝ) * realEvaluation p.domain.β (principalRight p.domain) := by
  unfold absLeTest at h
  rw [Bool.and_eq_true] at h
  have h1 := (nonnegTest_iff (pO p) p.domain (pO_correct p) _).1 h.1
  have h2 := (nonnegTest_iff (pO p) p.domain (pO_correct p) _).1 h.2
  rw [qeval_sub, qeval_smul, qeval_derivq] at h1
  rw [qeval_add, qeval_smul, qeval_derivq] at h2
  rw [abs_le]; constructor <;> linarith

theorem absLeOne_sound (p : ParrySourceParam) (x : QV p.1) (c : ℚ)
    (h1 : nonnegTest (pO p) (c • qone p.1 - x) = true)
    (h2 : nonnegTest (pO p) (c • qone p.1 + x) = true) : |qeval p.domain.β x| ≤ (c : ℝ) := by
  have a1 := (nonnegTest_iff (pO p) p.domain (pO_correct p) _).1 h1
  have a2 := (nonnegTest_iff (pO p) p.domain (pO_correct p) _).1 h2
  rw [qeval_sub, qeval_smul, qeval_qone p.pos] at a1
  rw [qeval_add, qeval_smul, qeval_qone p.pos] at a2
  rw [abs_le]; constructor <;> linarith

/-- The stable coordinates of `γ d` as exact fractions. -/
theorem qeval_gammaNum_eq (p : ParrySourceParam) (d : QV p.1) (i : Fin p.1.length) :
    qeval p.domain.β (gammaNum p.1 d i) =
      realEvaluation p.domain.β (principalRight p.domain) *
        powerBasisStableProjection p.domain (fun k => (d k : ℝ)) i := by
  have h := gammaNum_eq_smul p.domain (pP_pos p).ne' d
  have := congrFun h i
  simpa using this

theorem emptyTest_sound (p : ParrySourceParam) (ρ : ℚ) (d : QV p.1)
    (h : emptyTest (pO p) ρ d = true) :
    ∃ i, 2 * (ρ : ℝ) < |powerBasisStableProjection p.domain (fun k => (d k : ℝ)) i| := by
  unfold emptyTest at h
  rw [List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  simp only [materializeQVBox_eq] at hi
  refine ⟨i, ?_⟩
  have hP := pP_pos p
  rw [Bool.or_eq_true] at hi
  rcases hi with h1 | h1
  · have := (posTest_iff (pO p) p.domain (pO_correct p) _).1 h1
    rw [qeval_sub, qeval_smul, qeval_derivq, qeval_gammaNum_eq] at this
    push_cast at this
    have h3 : 2 * (ρ : ℝ) * realEvaluation p.domain.β (principalRight p.domain) <
        realEvaluation p.domain.β (principalRight p.domain) *
          powerBasisStableProjection p.domain (fun k => (d k : ℝ)) i := by linarith
    have h4 : 2 * (ρ : ℝ) < powerBasisStableProjection p.domain (fun k => (d k : ℝ)) i := by
      nlinarith
    exact h4.trans_le (le_abs_self _)
  · have := (posTest_iff (pO p) p.domain (pO_correct p) _).1 h1
    rw [qeval_sub, qeval_smul, qeval_derivq, qeval_neg, qeval_gammaNum_eq] at this
    push_cast at this
    have h4 : 2 * (ρ : ℝ) < -powerBasisStableProjection p.domain (fun k => (d k : ℝ)) i := by
      nlinarith
    exact h4.trans_le (neg_le_abs _)

/-- A computable copy of `digitQ`. -/
def digitQc (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N)) :
    QCoordinateState p.1.length :=
  rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight e.pre)

theorem digitQc_eq (p : ParrySourceParam) (e : PrefixSuffixStep (Fin p.scan.N)) :
    digitQc p e = digitQ p e := rfl

/-- The executable edge table. -/
def computedNeighborSteps (p : ParrySourceParam) : List (PrefixSuffixStep (Fin p.scan.N)) :=
  (finAlphabetTable p.scan.N).steps p.sigma

theorem computedNeighborSteps_eq (p : ParrySourceParam) : computedNeighborSteps p = pL p := by
  unfold computedNeighborSteps pL
  rw [parrySchema_derivedSubstitution]

def edgesOf (p : ParrySourceParam) : List (NEdge p.1 p.scan.N) :=
  let table := computedNeighborSteps p
  (List.finRange table.length).map fun i =>
    let e := table.get i
    let digit := materializeQVBox (digitQc p e)
    ⟨e.letter, e.parent, digit.down⟩

theorem edgesOf_eq (p : ParrySourceParam) : edgesOf p =
    (List.finRange (pL p).length).map (fun i =>
      (⟨pletter p i, pparent p i, digitQc p ((pL p).get i)⟩ : NEdge p.rel p.scan.N)) := by
  unfold edgesOf
  dsimp only
  rw [computedNeighborSteps_eq]
  simp only [materializeQVBox_eq]
  rfl

theorem mem_edgesOf (p : ParrySourceParam) (e : NEdge p.1 p.scan.N) :
    e ∈ edgesOf p ↔ ∃ i : pE p, e = ⟨pletter p i, pparent p i, digitQc p ((pL p).get i)⟩ := by
  rw [edgesOf_eq]
  simp [List.mem_map, List.mem_finRange, eq_comm]

/-- Contraction data check. -/
def chkContraction (p : ParrySourceParam) (K : ℕ) (bnd : Fin p.1.length → Fin p.1.length → ℚ)
    (θ : ℚ) : Bool :=
  (List.finRange p.1.length).all (fun i => (List.finRange p.1.length).all fun j =>
    absLeTest (pO p) (pmEntry p.1 K i j) (bnd i j)) &&
  (List.finRange p.1.length).all (fun i => decide (∑ j, bnd i j ≤ θ)) &&
  decide (0 ≤ θ ∧ θ < 1)

/-- Digit bounds check: `‖γ(β^k digit_e)‖ ≤ a k` for `k < K`. -/
def chkDigits (p : ParrySourceParam) (K : ℕ) (a : List ℚ) : Bool :=
  (List.range K).all fun k => decide (0 ≤ a.getD k 0) &&
    (edgesOf p).all fun e =>
      let state := betaPowerBox p.rel k e.digit
      (List.finRange p.1.length).all fun i =>
        absLeTest (pO p) (gammaNum p.1 state.down i) (a.getD k 0)

theorem proj_cpow (p : ParrySourceParam) (k : ℕ) (v : Fin p.1.length → ℝ) :
    cpow p.1 k (powerBasisStableProjection p.domain v) =
      powerBasisStableProjection p.domain (cpow p.1 k v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [cpow_succ', cpow_succ', ← powerBasisStableProjection_commutes p.domain p.law, ih]

theorem chkDigits_sound (p : ParrySourceParam) (K : ℕ) (a : List ℚ)
    (h : chkDigits p K a = true) (k : ℕ) (hk : k < K) (i : pE p) :
    ‖cpow p.1 k (pγ p (pdq p i)).val.1‖ ≤ (a.getD k 0 : ℝ) := by
  unfold chkDigits at h
  simp only [betaPowerBox_eq] at h
  rw [List.all_eq_true] at h
  have hk' := h k (List.mem_range.2 hk)
  rw [Bool.and_eq_true] at hk'
  have ha0 : (0 : ℝ) ≤ (a.getD k 0 : ℝ) := by exact_mod_cast of_decide_eq_true hk'.1
  have he := List.all_eq_true.1 hk'.2 ⟨pletter p i, pparent p i, digitQc p ((pL p).get i)⟩
    ((mem_edgesOf p _).2 ⟨i, rfl⟩)
  have hP := pP_pos p
  refine (pi_norm_le_iff_of_nonneg ha0).2 fun j => ?_
  have hj := absLeTest_sound p _ _ (List.all_eq_true.1 he j (List.mem_finRange j))
  rw [qeval_gammaNum_eq] at hj
  have e1 : cpow p.1 k (pγ p (pdq p i)).val.1 = powerBasisStableProjection p.domain
      (fun m => (((mulβ p.1)^[k] (digitQc p ((pL p).get i))) m : ℝ)) := by
    rw [pγ_fst, proj_cpow, cast_mulβ_iter]; rfl
  rw [e1, Real.norm_eq_abs]
  rw [e1] at *
  have hj' : |realEvaluation p.domain.β (principalRight p.domain) *
      powerBasisStableProjection p.domain
        (fun m => (((mulβ p.1)^[k] (digitQc p ((pL p).get i))) m : ℝ)) j| ≤
      (a.getD k 0 : ℝ) * realEvaluation p.domain.β (principalRight p.domain) := by
    simpa [qeval_gammaNum_eq] using hj
  rw [abs_mul, abs_of_pos hP] at hj'
  nlinarith [abs_nonneg (powerBasisStableProjection p.domain
        (fun m => (((mulβ p.1)^[k] (digitQc p ((pL p).get i))) m : ℝ)) j)]

theorem tile_sup_of_check (p : ParrySourceParam) (K : ℕ)
    (bnd : Fin p.1.length → Fin p.1.length → ℚ) (a : List ℚ) (θ ρ : ℚ)
    (h1 : chkContraction p K bnd θ = true) (h2 : chkDigits p K a = true)
    (h3 : 0 ≤ ρ) (h4 : ∑ k ∈ Finset.range K, a.getD k 0 + θ * ρ ≤ ρ) :
    ∀ b (x : PT p), x ∈ ptile p b → ‖x.val.1‖ ≤ (ρ : ℝ) := by
  unfold chkContraction at h1
  rw [Bool.and_eq_true, Bool.and_eq_true] at h1
  obtain ⟨⟨hA, hS⟩, hθ⟩ := h1
  have hθ' := of_decide_eq_true hθ
  have hb : ∀ i j, |qeval p.domain.β (pmEntry p.1 K i j)| ≤
      (bnd i j : ℝ) * realEvaluation p.domain.β (principalRight p.domain) := fun i j =>
    absLeTest_sound p _ _ (List.all_eq_true.1 (List.all_eq_true.1 hA i (List.mem_finRange i)) j
      (List.mem_finRange j))
  have hsum : ∀ i, ∑ j, (bnd i j : ℝ) ≤ (θ : ℝ) := by
    intro i
    have := of_decide_eq_true (List.all_eq_true.1 hS i (List.mem_finRange i))
    exact_mod_cast this
  intro b x hx
  refine ptile_sup_le p K bnd (θ := (θ : ℝ)) (ρ := (ρ : ℝ)) (fun k => (a.getD k 0 : ℝ))
    (pP_pos p) hb (by exact_mod_cast hθ'.1) (by exact_mod_cast hθ'.2) hsum ?_ ?_ ?_ (by exact_mod_cast h3) b x hx
  · intro k hk
    unfold chkDigits at h2
    have := (List.all_eq_true.1 h2 k (List.mem_range.2 hk))
    rw [Bool.and_eq_true] at this
    exact_mod_cast of_decide_eq_true this.1
  · intro k hk i
    exact chkDigits_sound p K a h2 k hk i
  · exact_mod_cast h4

theorem contact_empty_of_emptyTest (p : ParrySourceParam) {ρ : ℚ}
    (hρ : ∀ b (x : PT p), x ∈ ptile p b → ‖x.val.1‖ ≤ (ρ : ℝ))
    (d : PQ p) (b b' : Fin p.scan.N) (h : emptyTest (pO p) ρ d.val = true) :
    (sourceTiling p).contact d b b' = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := emptyTest_sound p ρ d.val h
  have := source_contact_coord_le p hρ d b b' hne i
  rw [pγ_fst] at this
  linarith

theorem rationalBetaPowMul_eq_iter (rel : List ℤ) (n : ℕ) (x : QV rel) :
    rationalBetaPowMul ⟨rel.length, rel.map Neg.neg⟩ n x = (mulβ rel)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, mulβ_eq_rationalBetaMul]; rfl

theorem invβ_int (rel : List ℤ) (h0 : rel.getD 0 0 = 1 ∨ rel.getD 0 0 = -1) (y : QV rel)
    (hy : ∀ i, ∃ z : ℤ, y i = z) : ∀ j, ∃ z : ℤ, invβ rel y j = z := by
  intro j
  have hpos : 0 < rel.length := Fin.pos j
  obtain ⟨z0, hz0⟩ := hy ⟨0, hpos⟩
  have ht : ∃ t : ℤ, y ⟨0, hpos⟩ / (rel.getD 0 0 : ℚ) = t := by
    rcases h0 with h | h
    · exact ⟨z0, by rw [hz0, h]; simp⟩
    · exact ⟨-z0, by rw [hz0, h]; simp [div_neg]⟩
  obtain ⟨t, ht⟩ := ht
  unfold invβ
  by_cases h1 : j.val + 1 = rel.length
  · simp only [h1, if_true]
    exact ⟨t, ht⟩
  · by_cases h2 : j.val + 1 < rel.length
    · simp only [h1, h2, if_false, dif_pos]
      obtain ⟨z1, hz1⟩ := hy ⟨j.val + 1, h2⟩
      exact ⟨z1 - rel.getD (j.val + 1) 0 * t, by rw [ht, hz1]; push_cast; ring⟩
    · simp only [h1, h2, if_false, dif_neg, not_false_eq_true]
      exact ⟨0, by simp⟩

theorem pQ_int (p : ParrySourceParam) (h0 : p.1.getD 0 0 = 1 ∨ p.1.getD 0 0 = -1) (q : PQ p) :
    ∀ i, ∃ z : ℤ, q.val i = z := by
  obtain ⟨n, v, _, hv⟩ := q.property
  have h1 : (mulβ p.1)^[n] q.val = rationalizeZVector p.1.length
      (latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight v) := by
    rw [← rationalBetaPowMul_eq_iter]; exact hv
  have hleft : Function.LeftInverse (invβ p.1) (mulβ p.1) := invβ_mulβ p.1 (rel0_ne_rat p)
  have h2 : q.val = (invβ p.1)^[n] ((mulβ p.1)^[n] q.val) := ((hleft.iterate n) q.val).symm
  have hint : ∀ m : ℕ, ∀ y : QV p.1, (∀ i, ∃ z : ℤ, y i = z) → ∀ i, ∃ z : ℤ, ((invβ p.1)^[m] y) i = z := by
    intro m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ih =>
      intro y hy
      rw [Function.iterate_succ_apply]
      exact ih _ (invβ_int p.1 h0 y hy)
  rw [h2]
  refine hint n _ ?_
  rw [h1]
  intro i
  exact ⟨zcoeff (latticePowerBasisVector p.1.length (finAlphabetTable p.scan.N) p.weight v) i.val, rfl⟩

/-- The letter weights as exact elements of `ℚ[β]`. -/
def wvec (p : ParrySourceParam) (b : Fin p.scan.N) : QV p.1 :=
  rationalizeZVector p.1.length (p.weight b)

theorem wvec_zero (p : ParrySourceParam) : wvec p ⟨0,p.scan_pos⟩ = qone p.rel := by
  funext i
  simp [wvec, rationalizeZVector_apply, p.weight_eq, zcoeff_ofFn, greedyVec_zero, qone]

/-- The normalization used by the constructor preserves the Perron order. -/
theorem source_value_scale_pos (p : ParrySourceParam) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : QV p.rel,
      (p.expanding () ()).value q = c * qeval p.domain.β q := by
  obtain ⟨c, _, hc⟩ := source_value_scale_ne_zero p
  have hw := (p.expanding () ()).letter ⟨0,p.scan_pos⟩
  rw [hc] at hw
  change c * qeval p.domain.β (wvec p ⟨0,p.scan_pos⟩) = _ at hw
  rw [wvec_zero, qeval_qone p.pos, mul_one] at hw
  refine ⟨c, ?_, hc⟩
  rw [hw]
  exact (p.perronData () ()).omega_dual_pos _

/-- Exact half-open Perron windows license a difference precisely by two strict bounds. -/
def windowLicense (p : ParrySourceParam) (d : QV p.rel)
    (b b' : Fin p.scan.N) : Bool :=
  posTest (pO p) (wvec p b' - d) && posTest (pO p) (wvec p b + d)

/-- Materialize the integer orbit weights once, rather than replaying the
greedy scanner at every coordinate access of every window query. -/
@[noinline] def cachedWeightData (p : ParrySourceParam) :
    CoordinateData p.scan.N (CoordinateData p.rel.length ℚ) :=
  coordinateData fun b => coordinateData (wvec p b)

def cachedWeightTable (p : ParrySourceParam) : Fin p.scan.N → QV p.rel :=
  fun b i => ((cachedWeightData p).down b).down i

theorem cachedWeightTable_eq (p : ParrySourceParam) : cachedWeightTable p = wvec p := by
  funext b i
  simp [cachedWeightTable, cachedWeightData]

structure NeighborWindowData (p : ParrySourceParam) where
  weights : CoordinateData p.scan.N (CoordinateData p.rel.length ℚ)
  oracle : SignOracle p.rel

def NeighborWindowData.test {p : ParrySourceParam} (cache : NeighborWindowData p)
    (d : QV p.rel) (b b' : Fin p.scan.N) : Bool :=
  posTest cache.oracle ((cache.weights.down b').down - d) &&
    posTest cache.oracle ((cache.weights.down b).down + d)

@[noinline] def cachedWindowData (p : ParrySourceParam) : NeighborWindowData p :=
  ⟨cachedWeightData p, pO p⟩

@[simp] theorem cachedWindowData_test_eq (p : ParrySourceParam) :
    (cachedWindowData p).test = windowLicense p := by
  funext d b b'
  simp [cachedWindowData, NeighborWindowData.test, cachedWeightData, windowLicense]

def cachedWindowLicense (p : ParrySourceParam) : QV p.rel → Fin p.scan.N → Fin p.scan.N → Bool :=
  (cachedWindowData p).test

theorem cachedWindowLicense_eq (p : ParrySourceParam) : cachedWindowLicense p = windowLicense p := by
  simp [cachedWindowLicense]

theorem windowLicense_of_windows (p : ParrySourceParam)
    (q q' : PQ p) (b b' : Fin p.scan.N)
    (hq : 0 ≤ pv p q ∧ pv p q < (p.perronData () ()).omega_dual b)
    (hq' : 0 ≤ pv p q' ∧ pv p q' < (p.perronData () ()).omega_dual b') :
    windowLicense p (q'-q).val b b' = true := by
  obtain ⟨c,hcpos,hc⟩ := source_value_scale_pos p
  have hω : ∀ a, (p.perronData () ()).omega_dual a = c * qeval p.domain.β (wvec p a) := by
    intro a
    have h := (p.expanding () ()).letter a
    rw [hc] at h
    exact h.symm
  have hv : ∀ x : PQ p, pv p x = c * qeval p.domain.β x.val := by
    intro x; rw [pv_apply,hc]
  rw [hv q, hω b] at hq
  rw [hv q', hω b'] at hq'
  have hd : qeval p.domain.β (q'-q).val = qeval p.domain.β q'.val - qeval p.domain.β q.val :=
    qeval_sub _ _ _
  simp only [windowLicense, Bool.and_eq_true]
  constructor
  · apply (posTest_iff (pO p) p.domain (pO_correct p) _).2
    rw [qeval_sub,hd]
    nlinarith
  · apply (posTest_iff (pO p) p.domain (pO_correct p) _).2
    rw [qeval_add,hd]
    nlinarith

/-- Only window-licensed, non-diagonal, non-certified-empty box candidates. -/
def licensedStartVerts (p : ParrySourceParam) (ρ : ℚ) (B : ℕ) : List (NVert p.rel p.scan.N) :=
  let cache := cachedWindowData p
  (startVerts (N := p.scan.N) (pO p) ρ B).filter fun v => cache.test v.1 v.2.1 v.2.2

/-- Window-licit differences have bounded evaluation. -/
theorem height_bound (p : ParrySourceParam) (Eb : ℚ)
    (hE : ∀ b, |qeval p.domain.β (wvec p b)| ≤ (Eb : ℝ))
    (q q' : PQ p) (b b' : Fin p.scan.N)
    (hq : 0 ≤ pv p q ∧ pv p q < (p.perronData () ()).omega_dual b)
    (hq' : 0 ≤ pv p q' ∧ pv p q' < (p.perronData () ()).omega_dual b') :
    |realEvaluation p.domain.β (fun i => ((q' - q).val i : ℝ))| ≤ (Eb : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := source_value_scale_ne_zero p
  have hω : ∀ b, (p.perronData () ()).omega_dual b = c * qeval p.domain.β (wvec p b) := by
    intro b
    have h := (p.expanding () ()).letter b
    rw [hc] at h
    exact h.symm
  have hv : ∀ x : PQ p, pv p x = c * realEvaluation p.domain.β (fun i => (x.val i : ℝ)) := by
    intro x; rw [pv_apply, hc]
  have hd : pv p (q' - q) = pv p q' - pv p q := map_sub _ _ _
  have habs : ∀ b, (p.perronData () ()).omega_dual b ≤ |c| * (Eb : ℝ) := by
    intro b
    rw [hω b]
    calc c * qeval p.domain.β (wvec p b) ≤ |c * qeval p.domain.β (wvec p b)| := le_abs_self _
      _ = |c| * |qeval p.domain.β (wvec p b)| := abs_mul _ _
      _ ≤ |c| * (Eb : ℝ) := mul_le_mul_of_nonneg_left (hE b) (abs_nonneg _)
  have h1 : |pv p (q' - q)| ≤ |c| * (Eb : ℝ) := by
    rw [hd, abs_le]
    constructor <;> nlinarith [habs b, habs b']
  rw [hv, abs_mul] at h1
  have hcpos : 0 < |c| := abs_pos.2 hc0
  have := (mul_le_mul_iff_of_pos_left hcpos).1 (by linarith : |c| * |realEvaluation p.domain.β (fun i => ((q' - q).val i : ℝ))| ≤ |c| * (Eb : ℝ))
  exact this

/-- The untrusted data of a neighbor-graph certificate. -/
structure NeighborData (p : ParrySourceParam) where
  K : ℕ
  bnd : Fin p.1.length → Fin p.1.length → ℚ
  a : List ℚ
  θ : ℚ
  ρ : ℚ
  Rb : ℚ
  Eb : ℚ
  Plow : ℚ
  B : ℕ
  s : ℚ
  Z : List (NVert p.1 p.scan.N)
  u : List ℚ

/-- Bounds feeding the coordinate box. -/
def chkBox (p : ParrySourceParam) (D : NeighborData p) : Bool :=
  decide (0 ≤ D.ρ) && decide (0 < D.Plow) &&
  nonnegTest (pO p) (derivq p.1 - D.Plow • qone p.1) &&
  (List.finRange p.1.length).all (fun i => absLeOne (pO p) (rq p.1 i) D.Rb) &&
  (List.finRange p.scan.N).all (fun b => absLeOne (pO p) (wvec p b) D.Eb) &&
  decide (2 * D.ρ + D.Eb * D.Rb / D.Plow ≤ D.B)

/-- Every licensed integer vector of the box is certified empty, diagonal, or listed. -/
def chkStart (p : ParrySourceParam) (D : NeighborData p) : Bool :=
  let cache := cachedWindowData p
  (intBox p.1.length D.B).all fun l =>
    let d := listToQV p.1 l
    emptyTest (pO p) D.ρ d || (List.finRange p.scan.N).all fun b => (List.finRange p.scan.N).all fun b' =>
      !cache.test d b b' || (decide (d = 0 ∧ b = b') || D.Z.contains (d, b, b'))

theorem chkStart_eq_uncached (p : ParrySourceParam) (D : NeighborData p) :
    chkStart p D = (intBox p.rel.length D.B).all (fun l =>
      let d := listToQV p.rel l
      emptyTest (pO p) D.ρ d || (List.finRange p.scan.N).all (fun b =>
        (List.finRange p.scan.N).all fun b' =>
          !windowLicense p d b b' || (decide (d = 0 ∧ b = b') || D.Z.contains (d,b,b')))) := by
  simp only [chkStart,cachedWindowData_test_eq]

/-- The checked filter retains every licensed, nonempty, distinct box contact. -/
theorem chkStart_retains (p : ParrySourceParam) (D : NeighborData p)
    (hc : chkStart p D = true) (l : List ℤ) (hl : l ∈ intBox p.rel.length D.B)
    (b b' : Fin p.scan.N)
    (hlic : windowLicense p (listToQV p.rel l) b b' = true)
    (hne : ¬ (listToQV p.rel l = 0 ∧ b = b'))
    (hempty : emptyTest (pO p) D.ρ (listToQV p.rel l) = false) :
    (listToQV p.rel l,b,b') ∈ D.Z := by
  rw [chkStart_eq_uncached] at hc
  have hr := List.all_eq_true.mp hc l hl
  simp only [hempty, Bool.false_or] at hr
  have hb := List.all_eq_true.mp (List.all_eq_true.mp hr b (List.mem_finRange b)) b'
    (List.mem_finRange b')
  simpa [hlic,hne] using hb


/-! ### The box check by Perron strips

For a fixed tail (every coordinate but the constant one) and letters `b, b'`, the licensed
constant coordinates form an interval: moving the constant coordinate by one moves the Perron
value of `d` by exactly one, while the licence asks `W_b + d > 0` and `W_{b'} - d > 0`. The ends
are conjectured from a rational approximation of `β` and then *verified* by two certified sign
tests; only the points inside are checked. A wrong conjecture (a miss) falls back to the full
column, so the check is sound either way (`chkStrip_sound`). -/

/-- A rational approximation of `β` (bisection of the relation polynomial in the certified slab). -/
def stripApprox (p : ParrySourceParam) : ℚ :=
  let polynomial := Foundations.RootIsolation.quotientRelationPolynomial p.rel
  let lo := p.certificate.slab.lower
  let hi := p.certificate.slab.upper
  let sLo := Foundations.RootIsolation.rationalSign (polynomial.eval lo)
  let bracket := (List.range 40).foldl (fun (r : ℚ × ℚ) _ =>
    let mid := (r.1 + r.2) / 2
    if Foundations.RootIsolation.rationalSign (polynomial.eval mid) == sLo then (mid, r.2) else (r.1, mid))
    (lo, hi)
  (bracket.1 + bracket.2) / 2

/-- Approximate real value of a coordinate vector. -/
def stripValue (p : ParrySourceParam) (x : QV p.rel) : ℚ :=
  (List.finRange p.rel.length).foldl (fun s i => s + x i * stripApprox p ^ (i : ℕ)) 0

/-- The conjectured strip `[lo, hi)` of constant coordinates (indices `k`, value `k - B`). -/
def stripGuess (p : ParrySourceParam) (B : ℕ) (tail : List ℤ) (b b' : Fin p.scan.N) : ℕ × ℕ :=
  let e := stripValue p (listToQV p.rel (0 :: tail))
  let lo : ℤ := ⌊(B : ℚ) - stripValue p (wvec p b) - e⌋ + 1
  let hi : ℤ := ⌈(B : ℚ) + stripValue p (wvec p b') - e⌉
  (lo.toNat, hi.toNat)

/-- The point test of the original box check, for one letter pair. -/
def stripPoint (p : ParrySourceParam) (D : NeighborData p) (tail : List ℤ) (b b' : Fin p.scan.N)
    (k : ℕ) : Bool :=
  let d := listToQV p.rel (((k : ℤ) - D.B) :: tail)
  emptyTest (pO p) D.ρ d || (!windowLicense p d b b' || (decide (d = 0 ∧ b = b') || D.Z.contains (d, b, b')))

/-- One column: verify the conjectured strip ends and check inside; on a miss, the full column. -/
def stripCol (p : ParrySourceParam) (D : NeighborData p) (tail : List ℤ) (b b' : Fin p.scan.N) : Bool :=
  let v := fun k : ℕ => listToQV p.rel (((k : ℤ) - D.B) :: tail)
  let count := 2 * D.B + 1
  let g := stripGuess p D.B tail b b'
  let hit := (decide (g.1 = 0) || !posTest (pO p) (wvec p b + v (g.1 - 1))) &&
    (decide (count ≤ g.2) || !posTest (pO p) (wvec p b' - v g.2))
  if hit then (List.range (min g.2 count - g.1)).all fun o => stripPoint p D tail b b' (g.1 + o)
  else (List.range count).all fun k => stripPoint p D tail b b' k

/-- **The box check by strips.** -/
def chkStrip (p : ParrySourceParam) (D : NeighborData p) : Bool :=
  (intBox (p.rel.length - 1) D.B).all fun tail =>
    (List.finRange p.scan.N).all fun b => (List.finRange p.scan.N).all fun b' => stripCol p D tail b b'

/-- Moving the constant coordinate moves the value by exactly the difference. -/
theorem qeval_listToQV_cons (p : ParrySourceParam) (a a' : ℤ) (tail : List ℤ) :
    qeval p.domain.β (listToQV p.rel (a :: tail)) =
      qeval p.domain.β (listToQV p.rel (a' :: tail)) + ((a - a' : ℤ) : ℝ) := by
  have h : listToQV p.rel (a :: tail) = listToQV p.rel (a' :: tail) + ((a - a' : ℤ) : ℚ) • qone p.rel := by
    funext i
    simp only [listToQV, Pi.add_apply, Pi.smul_apply, qone, smul_eq_mul]
    by_cases hi : i.val = 0
    · simp [hi]
    · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
      simp [hi, hj]
  rw [h, qeval_add, qeval_smul, qeval_qone p.pos]
  push_cast; ring

theorem stripCol_sound (p : ParrySourceParam) (D : NeighborData p) (tail : List ℤ)
    (b b' : Fin p.scan.N) (h : stripCol p D tail b b' = true) (t : ℕ) (ht : t < 2 * D.B + 1) :
    stripPoint p D tail b b' t = true := by
  have hpos := fun x => posTest_iff (pO p) p.domain (pO_correct p) x
  set v := fun k : ℕ => listToQV p.rel (((k : ℤ) - D.B) :: tail) with hv
  have hshift : ∀ k k' : ℕ, qeval p.domain.β (v k) = qeval p.domain.β (v k') + ((k : ℝ) - k') := by
    intro k k'
    rw [hv]; simp only
    rw [qeval_listToQV_cons p _ (((k' : ℤ) - D.B))]
    push_cast; ring
  unfold stripCol at h
  simp only at h
  set g := stripGuess p D.B tail b b'
  split_ifs at h with hhit
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hhit
    obtain ⟨hlo, hhi⟩ := hhit
    by_cases hin : g.1 ≤ t ∧ t < min g.2 (2 * D.B + 1)
    · have := List.all_eq_true.1 h (t - g.1) (List.mem_range.2 (by omega))
      rwa [show g.1 + (t - g.1) = t by omega] at this
    · -- outside the verified strip the licence fails, so the point test holds
      have hlic : windowLicense p (v t) b b' = false := by
        simp only [windowLicense, Bool.and_eq_false_iff]
        rcases Nat.lt_or_ge t g.1 with hlt | hge
        · right
          rcases hlo with h0 | h0
          · omega
          · rw [Bool.eq_false_iff]; intro hp
            have hp' := (hpos _).1 hp
            have hq : ¬ 0 < qeval p.domain.β (wvec p b + v (g.1 - 1)) := fun hq => by
              rw [← hpos] at hq; rw [hq] at h0; exact absurd h0 (by simp)
            rw [qeval_add] at hp' hq
            have := hshift t (g.1 - 1)
            have hle : (t : ℝ) ≤ ((g.1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t ≤ g.1 - 1)
            linarith
        · left
          have hge2 : g.2 ≤ t := by omega
          rcases hhi with h0 | h0
          · omega
          · rw [Bool.eq_false_iff]; intro hp
            have hp' := (hpos _).1 hp
            have hq : ¬ 0 < qeval p.domain.β (wvec p b' - v g.2) := fun hq => by
              rw [← hpos] at hq; rw [hq] at h0; exact absurd h0 (by simp)
            rw [qeval_sub] at hp' hq
            have := hshift t g.2
            have hle : ((g.2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hge2
            linarith
      unfold stripPoint
      simp only
      rw [show listToQV p.rel (((t : ℤ) - D.B) :: tail) = v t from rfl, hlic]
      simp
  · exact List.all_eq_true.1 h t (List.mem_range.2 ht)

/-- **Soundness of the strip check:** it implies the original box check. -/
theorem chkStrip_sound (p : ParrySourceParam) (D : NeighborData p) (h : chkStrip p D = true) :
    chkStart p D = true := by
  rw [chkStart_eq_uncached]
  obtain ⟨m, hm⟩ : ∃ m, p.rel.length = m + 1 := ⟨p.rel.length - 1, by have := p.pos; omega⟩
  apply List.all_eq_true.2
  intro l hl
  rw [hm, intBox, List.mem_flatMap] at hl
  obtain ⟨tail, htail, hl⟩ := hl
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
  have ht' := List.mem_range.1 ht
  have hcol : ∀ b b', stripCol p D tail b b' = true := by
    intro b b'
    have h1 := List.all_eq_true.1 h tail (by rw [hm]; simpa using htail)
    exact List.all_eq_true.1 (List.all_eq_true.1 h1 b (List.mem_finRange b)) b' (List.mem_finRange b')
  by_cases hE : emptyTest (pO p) D.ρ (listToQV p.rel (((t : ℤ) - D.B) :: tail)) = true
  · simp [hE]
  · simp only [Bool.or_eq_true, hE]
    right
    apply List.all_eq_true.2; intro b _
    apply List.all_eq_true.2; intro b' _
    have := stripCol_sound p D tail b b' (hcol b b') t ht'
    unfold stripPoint at this
    simpa [hE] using this

/-- Closure, drift and `s < β`. -/
def chkGraph (p : ParrySourceParam) (D : NeighborData p) : Bool :=
  closureOKWithExtraEmpty (edgesOf p) (pO p) D.ρ localizedFractionOutside D.Z &&
    driftOK (edgesOf p) D.Z D.u D.s &&
  posTest (pO p) (mulβ p.1 (qone p.1) - D.s • qone p.1)

/-- **The neighbor-graph check.** -/
def neighborCheck (p : ParrySourceParam) (D : NeighborData p) : Bool :=
  chkContraction p D.K D.bnd D.θ && chkDigits p D.K D.a &&
  decide (0 ≤ D.ρ ∧ ∑ k ∈ Finset.range D.K, D.a.getD k 0 + D.θ * D.ρ ≤ D.ρ) &&
  chkBox p D && chkStrip p D && chkGraph p D

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
