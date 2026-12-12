import Foundations.Substitutions.GreedyBoundCertificateBridge
import Foundations.Substitutions.GreedyScannerCorrect

/-!
# Finiteness of greedy expansions of `ℤ[β]∩[0,1)`: absorbing box

Every integer vector `z` with real value in `[0,1)` has a greedy orbit that eventually enters an
explicit box.  The certificate's Stein form contracts the energy geometrically towards the drift
level `E* = 2K·db/m`, and the slab coercivity turns an energy bound at a point of the slab into a
coordinate bound.  Nothing here is a search: the radius is a closed formula in the certificate.
-/

namespace Foundations.Substitutions

open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.FiniteAdelicCarrier.Executable Foundations.RootIsolation ParryReturn
open scoped BigOperators

variable {rel : List ℤ}

/-- The drift-level energy `E* = 2K·db/m`. -/
def GreedyBoundCertificate.driftLevel (C : GreedyBoundCertificate rel) : ℚ :=
  2 * C.stein.upperFactor *
    C.stein.driftBudget (greedyBoundMatrix rel) (greedyBoundUnit rel) C.digitBound / C.stein.margin

/-- Radius of the absorbing box. -/
def GreedyBoundCertificate.absorbRadius (C : GreedyBoundCertificate rel) : ℕ :=
  integerNormRadius ((C.driftLevel + 1 + C.slab.tau) / C.slab.margin)

theorem energy_eventually_small (a db : ℚ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hdb : 0 ≤ db)
    (E : ℕ → ℚ) (hrec : ∀ k, E (k + 1) ≤ a * E k + db) :
    ∃ k, E k ≤ db / (1 - a) + 1 := by
  have h1a : 0 < 1 - a := by linarith
  set Es := db / (1 - a) with hEs
  have hfix : a * Es + db = Es := by rw [hEs]; field_simp; ring
  have hdec : ∀ k, E k - Es ≤ a ^ k * (E 0 - Es) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := hrec k
      calc E (k + 1) - Es ≤ a * E k + db - Es := by linarith
        _ = a * (E k - Es) := by linarith
        _ ≤ a * (a ^ k * (E 0 - Es)) := mul_le_mul_of_nonneg_left ih ha0
        _ = a ^ (k + 1) * (E 0 - Es) := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℚ) < 1 / (|E 0 - Es| + 1) by positivity) ha1
  refine ⟨k, ?_⟩
  have hpos : 0 ≤ a ^ k := pow_nonneg ha0 k
  have h2 : a ^ k * (E 0 - Es) ≤ a ^ k * |E 0 - Es| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hpos
  have h3 : a ^ k * |E 0 - Es| < 1 := by
    have : a ^ k * (|E 0 - Es| + 1) < 1 := by
      calc a ^ k * (|E 0 - Es| + 1) < 1 / (|E 0 - Es| + 1) * (|E 0 - Es| + 1) := by
            gcongr
        _ = 1 := by field_simp
    nlinarith [abs_nonneg (E 0 - Es)]
  linarith [hdec k]

/-- **Absorption.**  The greedy orbit of any integer vector with real value in `[0,1)` enters the
explicit box of radius `absorbRadius`. -/
theorem GreedyBoundCertificate.greedy_absorbed (C : GreedyBoundCertificate rel)
    (hc : C.check = true) (D : GreedyMethodDomain rel)
    (hb : (C.slab.lower : ℝ) ≤ D.β ∧ D.β ≤ (C.slab.upper : ℝ))
    (z : Fin rel.length → ℤ) (h0 : 0 ≤ greedyRealEval z D.β) (h1 : greedyRealEval z D.β < 1) :
    ∃ k, ∀ i, |(greedyT rel D.pos D.β)^[k] z i| ≤ (C.absorbRadius : ℤ) := by
  have hs := C.checked hc
  let v : ℕ → Fin rel.length → ℤ := fun k => (greedyT rel D.pos D.β)^[k] z
  have hv0 : v 0 = z := rfl
  have hvs : ∀ k, v (k + 1) = greedyT rel D.pos D.β (v k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hev : ∀ k, 0 ≤ greedyRealEval (v k) D.β ∧ greedyRealEval (v k) D.β < 1 := by
    intro k; induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih =>
      rw [hvs]
      unfold greedyT
      rw [greedyRealEval_step rel D.pos D.β _ _ D.root]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  let d : ℕ → ℚ := fun k => (⌊D.β * greedyRealEval (v k) D.β⌋ : ℤ)
  have hD : 0 ≤ C.digitBound := by unfold GreedyBoundCertificate.digitBound; positivity
  have hceil : (C.slab.upper : ℝ) ≤ (C.digitBound : ℝ) := by
    exact_mod_cast (Nat.le_ceil C.slab.upper)
  have hd : ∀ k, |d k| ≤ C.digitBound := by
    intro k
    obtain ⟨e0, e1⟩ := hev k
    have hnonneg : 0 ≤ ⌊D.β * greedyRealEval (v k) D.β⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by linarith [D.one_lt]) e0)
    have hf := Int.floor_le (D.β * greedyRealEval (v k) D.β)
    have hm := mul_le_mul_of_nonneg_left e1.le (show 0 ≤ D.β by linarith [D.one_lt])
    have hupper : ((⌊D.β * greedyRealEval (v k) D.β⌋ : ℤ) : ℝ) ≤ (C.digitBound : ℝ) := by
      linarith [hb.2]
    have hn : 0 ≤ d k := by dsimp [d]; exact_mod_cast hnonneg
    rw [abs_of_nonneg hn]
    dsimp [d]
    exact_mod_cast hupper
  have hstep : ∀ k, (fun i => (v (k+1) i : ℚ)) =
      (greedyBoundMatrix rel).mulVec (fun i => (v k i : ℚ)) - d k • greedyBoundUnit rel := by
    intro k
    rw [hvs]
    exact greedyBoundMatrix_step rel D.pos (v k) _
  -- the energy recurrence
  set a : ℚ := 1 - C.stein.margin / (2 * C.stein.upperFactor) with ha
  obtain ⟨ha0, -, -⟩ := C.stein.augmented_cap_rule (greedyBoundMatrix rel) hs.2.2.1
    (greedyBoundUnit rel) (greedyBoundUnit rel) C.digitBound C.slab.tau
  have hm : 0 < C.stein.margin := (of_decide_eq_true hs.2.2.1).2.1
  have hU : 0 < C.stein.upperFactor := by
    unfold SteinCertificate.upperFactor
    have := formSize_nonneg C.stein.form
    linarith
  have ha1 : a < 1 := by
    rw [ha]; have : 0 < C.stein.margin / (2 * C.stein.upperFactor) := by positivity
    linarith
  have hdb : 0 ≤ C.stein.driftBudget (greedyBoundMatrix rel) (greedyBoundUnit rel) C.digitBound := by
    unfold SteinCertificate.driftBudget
    have := squareNorm_nonneg (C.stein.forcingRow (greedyBoundMatrix rel) (greedyBoundUnit rel))
    positivity
  have hrec : ∀ k, energy C.stein.form (fun i => (v (k+1) i : ℚ)) ≤
      a * energy C.stein.form (fun i => (v k i : ℚ)) +
        C.stein.driftBudget (greedyBoundMatrix rel) (greedyBoundUnit rel) C.digitBound := by
    intro k
    have hr := C.stein.driven_recurrence (greedyBoundMatrix rel) hs.2.2.1
      (greedyBoundUnit rel) (fun i => (v k i : ℚ)) C.digitBound (d k) hD (hd k)
    rw [← hstep k] at hr
    exact hr
  obtain ⟨k, hk⟩ := energy_eventually_small a _ ha0 ha1 hdb
    (fun k => energy C.stein.form (fun i => (v k i : ℚ))) hrec
  have hlevel : C.stein.driftBudget (greedyBoundMatrix rel) (greedyBoundUnit rel) C.digitBound /
      (1 - a) = C.driftLevel := by
    unfold GreedyBoundCertificate.driftLevel
    rw [ha, show (1 : ℚ) - (1 - C.stein.margin / (2 * C.stein.upperFactor)) =
      C.stein.margin / (2 * C.stein.upperFactor) by ring]
    field_simp
  rw [hlevel] at hk
  refine ⟨k, ?_⟩
  have htau : 0 ≤ C.slab.tau := (of_decide_eq_true hs.2.2.2).2.1
  have hreg : realSteinRegion C.stein.form C.slab.tau (C.driftLevel + 1 + C.slab.tau) D.β (v k) := by
    obtain ⟨e0, e1⟩ := hev k
    have e0' : 0 ≤ realPowerEvaluation D.β (v k) := e0
    have e1' : realPowerEvaluation D.β (v k) < 1 := e1
    refine ⟨e0', e1', ?_⟩
    have hsq : (realPowerEvaluation D.β (v k)) ^ 2 ≤ 1 := by nlinarith [e0', e1']
    have hmul := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (C.slab.tau : ℝ) by exact_mod_cast htau)
    have hkR : (energy C.stein.form (fun i => (v k i : ℚ)) : ℝ) ≤ (C.driftLevel : ℝ) + 1 := by
      exact_mod_cast hk
    push_cast
    linarith
  exact realSteinRegion_enumeration_bound C.slab C.stein.form hs.2.2.2 D.β hb _ (v k) hreg

end Foundations.Substitutions
