import Foundations.Spectral.RationalSlabCoercivity
import Foundations.Spectral.ExactSteinRegion

/-!
# Scalar bridge for the actual ellipsoid-slab

All computational data are rational. This proof-only file extends the
checked rational inequality to a real principal parameter by continuity
and rational density; no complex eigenvalue estimate is used.
-/

namespace Foundations.Spectral.RationalLyapunov

open scoped BigOperators Matrix

noncomputable def realPowerEvaluation {n : ℕ} (t : ℝ) (v : Fin n → ℤ) : ℝ :=
  ∑ i, (v i : ℝ)*t^i.val

theorem realPowerEvaluation_rat {n : ℕ} (t : ℚ) (v : Fin n → ℤ) :
    realPowerEvaluation (t : ℝ) v = (powerEvaluation t (fun i => (v i : ℚ)) : ℝ) := by
  simp [realPowerEvaluation,powerEvaluation]

theorem SlabCoercivityCertificate.coercivity_at_real {n : ℕ}
    (S : SlabCoercivityCertificate n) (H : Matrix (Fin n) (Fin n) ℚ)
    (hs : S.check H = true) (beta : ℝ)
    (hb : (S.lower : ℝ) ≤ beta ∧ beta ≤ (S.upper : ℝ)) (v : Fin n → ℤ) :
    (S.margin : ℝ)*(squareNorm (fun i => (v i : ℚ)) : ℝ) ≤
      (energy H (fun i => (v i : ℚ)) : ℝ)+(S.tau : ℝ)*(realPowerEvaluation beta v)^2 := by
  have hq : ∀ t : ℚ, S.lower ≤ t → t ≤ S.upper →
      (S.margin : ℝ)*(squareNorm (fun i => (v i : ℚ)) : ℝ) ≤
        (energy H (fun i => (v i : ℚ)) : ℝ)+(S.tau : ℝ)*(realPowerEvaluation (t : ℝ) v)^2 := by
    intro t hl hu
    rw [realPowerEvaluation_rat]
    exact_mod_cast S.coercivity H hs t ⟨hl,hu⟩ (fun i => (v i : ℚ))
  have horder : S.lower ≤ S.upper := (of_decide_eq_true hs).1
  by_cases hl : beta = (S.lower : ℝ)
  · subst beta
    exact hq S.lower le_rfl horder
  by_cases hu : beta = (S.upper : ℝ)
  · subst beta
    exact hq S.upper horder le_rfl
  have hl' : (S.lower : ℝ) < beta := lt_of_le_of_ne hb.1 (Ne.symm hl)
  have hu' : beta < (S.upper : ℝ) := lt_of_le_of_ne hb.2 hu
  let f : ℝ → ℝ := fun t =>
    (energy H (fun i => (v i : ℚ)) : ℝ)+(S.tau : ℝ)*(realPowerEvaluation t v)^2-
      (S.margin : ℝ)*(squareNorm (fun i => (v i : ℚ)) : ℝ)
  have hcont : ContinuousAt f beta := by unfold f realPowerEvaluation;fun_prop
  by_contra h
  have hneg : f beta < 0 := by dsimp [f];linarith
  have hev : ∀ᶠ t in nhds beta, f t < 0 := hcont.eventually_lt continuousAt_const hneg
  obtain ⟨e,he,hball⟩ := Metric.eventually_nhds_iff.mp hev
  let l := max (S.lower : ℝ) (beta-e/2)
  let u := min (S.upper : ℝ) (beta+e/2)
  have hlb : l < beta := max_lt hl' (by linarith)
  have hbu : beta < u := lt_min hu' (by linarith)
  obtain ⟨q,hql,hqu⟩ := exists_rat_btwn (hlb.trans hbu)
  have hql' : (S.lower : ℝ) < (q : ℝ) := (le_max_left _ _).trans_lt hql
  have hqu' : (q : ℝ) < (S.upper : ℝ) := hqu.trans_le (min_le_left _ _)
  have hqlo : beta-e/2 < (q : ℝ) := (le_max_right _ _).trans_lt hql
  have hqhi : (q : ℝ) < beta+e/2 := hqu.trans_le (min_le_right _ _)
  have hdist : dist (q : ℝ) beta < e := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hbad := hball hdist
  have hgood := hq q (by exact_mod_cast hql'.le) (by exact_mod_cast hqu'.le)
  dsimp [f] at hbad
  linarith

/-- The actual lattice region: a positive ellipsoid at the principal root
intersected with the strict principal slab. -/
def realSteinRegion {n : ℕ} (H : Matrix (Fin n) (Fin n) ℚ)
    (tau cap : ℚ) (beta : ℝ) (v : Fin n → ℤ) : Prop :=
  0 ≤ realPowerEvaluation beta v ∧ realPowerEvaluation beta v < 1 ∧
    (energy H (fun i => (v i : ℚ)) : ℝ)+(tau : ℝ)*(realPowerEvaluation beta v)^2 ≤ (cap : ℝ)

/-- The chosen cap makes the ENTIRE region invariant under a bounded
digit step preserving the principal slab, not only the observed orbit. -/
theorem realSteinRegion_step_invariant {n : ℕ} (C : SteinCertificate n)
    (S : SlabCoercivityCertificate n) (A : Matrix (Fin n) (Fin n) ℚ)
    (hc : C.check A = true) (hs : S.check C.form = true)
    (u initial : Fin n → ℚ) (D d : ℚ) (hD : 0 ≤ D) (hd : |d| ≤ D)
    (beta : ℝ) (v w : Fin n → ℤ)
    (hstep : (fun i => (w i : ℚ)) = A.mulVec (fun i => (v i : ℚ))-d • u)
    (hv : realSteinRegion C.form S.tau (C.augmentedCap A u initial D S.tau) beta v)
    (hw : 0 ≤ realPowerEvaluation beta w ∧ realPowerEvaluation beta w < 1) :
    realSteinRegion C.form S.tau (C.augmentedCap A u initial D S.tau) beta w := by
  refine ⟨hw.1,hw.2,?_⟩
  have hQ := C.driven_recurrence A hc u (fun i => (v i : ℚ)) D d hD hd
  rw [← hstep] at hQ
  have hrec : (energy C.form (fun i => (w i : ℚ)) : ℝ) ≤
      ((1-C.margin/(2*C.upperFactor) : ℚ) : ℝ)*(energy C.form (fun i => (v i : ℚ)) : ℝ)+
        (C.driftBudget A u D : ℝ) := by exact_mod_cast hQ
  obtain ⟨ha,hinit,hcap⟩ := C.augmented_cap_rule A hc u initial D S.tau
  have har : 0 ≤ ((1-C.margin/(2*C.upperFactor) : ℚ) : ℝ) := by exact_mod_cast ha
  have htr : 0 ≤ (S.tau : ℝ) := by exact_mod_cast (of_decide_eq_true hs).2.1
  have hnonneg : 0 ≤ (S.tau : ℝ)*(realPowerEvaluation beta v)^2 := mul_nonneg htr (sq_nonneg _)
  have hmono := mul_le_mul_of_nonneg_left
    (show (energy C.form (fun i => (v i : ℚ)) : ℝ) ≤
      (energy C.form (fun i => (v i : ℚ)) : ℝ)+(S.tau : ℝ)*(realPowerEvaluation beta v)^2 by linarith) har
  have hprev := mul_le_mul_of_nonneg_left hv.2.2 har
  have hsq : (realPowerEvaluation beta w)^2 ≤ 1 := by nlinarith [hw.1,hw.2]
  have hterm := mul_le_mul_of_nonneg_left hsq htr
  have hbound : ((1-C.margin/(2*C.upperFactor) : ℚ) : ℝ)*
      (C.augmentedCap A u initial D S.tau : ℝ)+(C.driftBudget A u D : ℝ)+(S.tau : ℝ) ≤
      (C.augmentedCap A u initial D S.tau : ℝ) := by exact_mod_cast hcap
  linarith

theorem realSteinRegion_enumeration_bound {n : ℕ} (S : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) (hs : S.check H = true)
    (beta : ℝ) (hb : (S.lower : ℝ) ≤ beta ∧ beta ≤ (S.upper : ℝ))
    (cap : ℚ) (v : Fin n → ℤ) (hv : realSteinRegion H S.tau cap beta v) :
    ∀ i, |v i| ≤ (integerNormRadius (cap/S.margin) : ℤ) := by
  have he := S.coercivity_at_real H hs beta hb v
  have hQ : S.margin*squareNorm (fun i => (v i : ℚ)) ≤ cap := by
    have hr : (S.margin : ℝ)*(squareNorm (fun i => (v i : ℚ)) : ℝ) ≤ (cap : ℝ) :=
      he.trans hv.2.2
    exact_mod_cast hr
  have hm : 0 < S.margin := (of_decide_eq_true hs).2.2.1
  apply integerNormRadius_bound
  apply (le_div_iff₀ hm).mpr
  nlinarith

/-- Once the sign producer supplies the exact predicate specification,
the reference enumeration equals ALL lattice points of the actual region.
The enclosing window never enters the resulting carrier cardinality. -/
theorem exact_realSteinRegion_enumeration {n : ℕ} (S : SlabCoercivityCertificate n)
    (H : Matrix (Fin n) (Fin n) ℚ) (hs : S.check H = true)
    (beta : ℝ) (hb : (S.lower : ℝ) ≤ beta ∧ beta ≤ (S.upper : ℝ)) (cap : ℚ)
    (inside : (Fin n → ℤ) → Bool)
    (hspec : ∀ v, inside v = true ↔ realSteinRegion H S.tau cap beta v) (v : Fin n → ℤ) :
    v ∈ exactRegionPoints n (integerNormRadius (cap/S.margin)) inside ↔
      realSteinRegion H S.tau cap beta v := by
  rw [exactRegionPoints_complete (fun w hw =>
    realSteinRegion_enumeration_bound S H hs beta hb cap w ((hspec w).mp hw))]
  exact hspec v

end Foundations.Spectral.RationalLyapunov
