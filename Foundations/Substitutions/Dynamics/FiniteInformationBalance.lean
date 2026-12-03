import Mathlib
import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-! Exact information balance on a finite indexed flow. An edge's identity
is retained even when several edges have identical endpoints. The divergence
is defined from the supplied flow, so the main identity assumes no stationarity.
Stationarity is the explicit finite zero-divergence check in the corollary. -/
namespace Foundations.Substitutions.Dynamics.FiniteInformationBalance

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def divergence (source target : E → V) (flow : E → ℝ) (v : V) : ℝ :=
  (∑ e ∈ Finset.univ.filter (fun e => source e = v), flow e) -
    ∑ e ∈ Finset.univ.filter (fun e => target e = v), flow e

/-- Any endpoint correction averages to its exact divergence pairing.
This also records the correction for a nonstationary frontier. -/
theorem coboundary_balance (source target : E → V) (flow : E → ℝ) (g : V → ℝ) :
    (∑ e, flow e * (g (source e) - g (target e))) =
      ∑ v, g v * divergence source target flow v := by
  classical
  have h (f : E → V) :
      (∑ v, g v * ∑ e ∈ Finset.univ.filter (fun e => f e = v), flow e) =
        ∑ e, flow e * g (f e) := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp [mul_comm]
  simp only [divergence, mul_sub, Finset.sum_sub_distrib]
  rw [h source, h target]

noncomputable def expansionProbability (lam : ℝ) (cell : V → ℝ) (source target : E → V) (e : E) : ℝ :=
  cell (target e) / (lam * cell (source e))

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem expansionInformation_edge (lam : ℝ) (positive : 0 < lam)
    (cell : V → ℝ) (cellpos : ∀ v, 0 < cell v) (source target : E → V) (e : E) :
    -Real.log (expansionProbability lam cell source target e) =
      Real.log lam + Real.log (cell (source e)) - Real.log (cell (target e)) := by
  rw [expansionProbability, Real.log_div (cellpos _).ne'
    (mul_ne_zero positive.ne' (cellpos _).ne'),
    Real.log_mul positive.ne' (cellpos _).ne']
  ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The natural scalar path action is a length term plus an endpoint
potential. It has no equal-depth parallel-path curvature. This concerns
overlap/Haar mass; it does not identify that measure with stress-energy. -/
theorem expansionInformation_path (lam : ℝ) (positive : 0 < lam)
    (cell : V → ℝ) (cellpos : ∀ v, 0 < cell v) (source target : E → V)
    {u v : V} {p : List E} (path : OriginalHistoryMemory.Walk source target u p v) :
    ((p.map fun e => -Real.log (expansionProbability lam cell source target e)).sum) =
      (p.length : ℝ)*Real.log lam+Real.log (cell u)-Real.log (cell v) := by
  induction path with
  | nil v => simp
  | cons e path ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [expansionInformation_edge lam positive cell cellpos source target e,ih]
    ring

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem equal_depth_paths_equal_scalar_action (lam : ℝ) (positive : 0 < lam)
    (cell : V → ℝ) (cellpos : ∀ v, 0 < cell v) (source target : E → V)
    {u v : V} {p q : List E} (left : OriginalHistoryMemory.Walk source target u p v)
    (right : OriginalHistoryMemory.Walk source target u q v) (sameDepth : p.length=q.length) :
    (p.map fun e => -Real.log (expansionProbability lam cell source target e)).sum =
      (q.map fun e => -Real.log (expansionProbability lam cell source target e)).sum := by
  rw [expansionInformation_path lam positive cell cellpos source target left,
    expansionInformation_path lam positive cell cellpos source target right,sameDepth]

/-- A finite conserved NC memory need not add ANY information rate. The
expansion term and the divergence correction account for the entire rate;
no assertion about original incidence factors is smuggled into this identity. -/
theorem expansionInformation_balance (lam : ℝ) (positive : 0 < lam)
    (cell : V → ℝ) (cellpos : ∀ v, 0 < cell v) (source target : E → V) (flow : E → ℝ) :
    (∑ e, flow e * (-Real.log (expansionProbability lam cell source target e))) =
      Real.log lam * (∑ e, flow e) +
        ∑ v, Real.log (cell v) * divergence source target flow v := by
  simp_rw [expansionInformation_edge lam positive cell cellpos source target]
  have he (e : E) :
      flow e * (Real.log lam + Real.log (cell (source e)) - Real.log (cell (target e))) =
      Real.log lam * flow e + flow e *
        (Real.log (cell (source e)) - Real.log (cell (target e))) := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    coboundary_balance source target flow (fun v => Real.log (cell v))]

theorem expansionInformation_stationary (lam : ℝ) (positive : 0 < lam)
    (cell : V → ℝ) (cellpos : ∀ v, 0 < cell v) (source target : E → V) (flow : E → ℝ)
    (normalized : (∑ e, flow e) = 1)
    (balanced : ∀ v, divergence source target flow v = 0) :
    (∑ e, flow e * (-Real.log (expansionProbability lam cell source target e))) =
      Real.log lam := by
  rw [expansionInformation_balance lam positive cell cellpos source target flow, normalized]
  simp [balanced]

/-- Logarithmic cost of selecting an event from a finite original law.
The conditional weights are DEFINED by normalization of that event. -/
noncomputable def selectionLogRatio (I : Finset E) (w : E → ℝ) : ℝ :=
  let mass := ∑ e ∈ I, w e
  ∑ e ∈ I, (w e / mass) * Real.log ((w e / mass) / w e)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- For a probability law this is precisely the information cost of
conditioning on the selected event. No entropy theorem is imported as an
assumption: the identity follows from the defined finite log-ratio sum. -/
theorem selectionLogRatio_eq (I : Finset E) (w : E → ℝ)
    (nonnegative : ∀ e ∈ I, 0 ≤ w e) (positive : 0 < ∑ e ∈ I, w e) :
    selectionLogRatio I w = -Real.log (∑ e ∈ I, w e) := by
  let mass := ∑ e ∈ I, w e
  have hm : 0 < mass := positive
  have he (e : E) (member : e ∈ I) :
      (w e / mass) * Real.log ((w e / mass) / w e) =
        (w e / mass) * (-Real.log mass) := by
    by_cases hz : w e = 0
    · simp [hz]
    · have hpos : 0 < w e := lt_of_le_of_ne (nonnegative e member) (Ne.symm hz)
      have hr : (w e / mass) / w e = mass⁻¹ := by field_simp
      rw [hr, Real.log_inv]
  change (∑ e ∈ I, (w e / mass) * Real.log ((w e / mass) / w e)) = _
  rw [Finset.sum_congr rfl he, ← Finset.sum_mul, ← Finset.sum_div]
  change (mass / mass) * (-Real.log mass) = -Real.log mass
  rw [div_self hm.ne', one_mul]

end Foundations.Substitutions.Dynamics.FiniteInformationBalance
