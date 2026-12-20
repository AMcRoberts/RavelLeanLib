import Foundations.Substitutions.WilsonTick.RavelTracePeakPosition

/-! # Trace measures in units of a measured envelope radius -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
open scoped NNReal ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ}

def resolution (N : ℕ) (r : ℝ) := r * ((N:ℝ)+2)

def scaledTrace (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (r : ℝ) (n : ℕ) :=
  zoomWeight r * (traceNormalization g slope N ^ 2 * ravelTwoPoint g slope N p n)

/-- An exact law per radius and lattice. The change of units divides space
by r, hence multiplies energies by r and spectral weights by zoomWeight r. -/
theorem scaled_unwrap (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) (hn : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    ∃ μ : FiniteMeasure TraceEnergyCoordinate,
      Unwrapped (scaledTrace g slope N p r) (ravelLattice g slope N p).val (resolution N r)⁻¹ μ := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have hp : 0 < resolution N r := by unfold resolution; positivity
  obtain ⟨d,E,b,he,hb,h⟩ := periodic_trace_spectrum W.haar
    (ravel_lattice_even slope N p) (by nlinarith) (ravel_beta_nonneg hs.le N p)
    (inv_pos.mpr hp) (Real.sqrt (zoomWeight r) * traceNormalization g slope N)
  have hw : 0 ≤ zoomWeight r := by unfold zoomWeight; positivity
  simp only [mul_pow,Real.sq_sqrt hw,mul_assoc (zoomWeight r)] at h
  exact unwrap_spectrum (inv_pos.mpr hp) (ravelLattice g slope N p).pos E b he hb h

def scaledLaw (g : GaugeGroup) (hs : 0 < slope) (N p : ℕ) (r : ℝ) :
    FiniteMeasure TraceEnergyCoordinate :=
  if h : 1 ≤ N ∧ 0 < r then (scaled_unwrap g hs N p h.1 h.2).choose else 0

theorem scaledLaw_eq (g : GaugeGroup) (hs : 0 < slope) {N p : ℕ} (hn : 1 ≤ N)
    {r : ℝ} (hr : 0 < r) :
    Unwrapped (scaledTrace g slope N p r) (ravelLattice g slope N p).val
      (resolution N r)⁻¹ (scaledLaw g hs N p r) := by
  rw [scaledLaw,dif_pos (show 1 ≤ N ∧ 0 < r from ⟨hn,hr⟩)]
  exact (scaled_unwrap g hs N p hn hr).choose_spec

theorem scaled_address (N : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    |(oddAddress N (r*t) : ℝ) * (resolution N r)⁻¹ - t| ≤ (resolution N r)⁻¹ := by
  have hp : 0 < resolution N r := by unfold resolution; positivity
  obtain ⟨a,b⟩ := oddScale_bounds (mul_pos hr ht).le N
  rw [abs_le,← div_eq_mul_inv,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hp,div_le_iff₀ hp,add_mul,add_mul,neg_mul,inv_mul_cancel₀ hp.ne']
  unfold resolution oddAddress
  constructor <;> linarith

theorem scaled_address_limit {N : ℕ → ℕ} {r : ℕ → ℝ}
    (hr : ∀ᶠ i in atTop, 0 < r i)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => (oddAddress (N i) (r i*t) : ℝ) * (resolution (N i) (r i))⁻¹)
      atTop (𝓝 t) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hr,mesh.inv_tendsto_atTop.eventually (gt_mem_nhds he)] with i hp hi
  rw [Real.dist_eq]
  exact (scaled_address _ hp ht).trans_lt hi

theorem scaled_earlier {r u : ℝ} (hr : 0 < r) (h1 : r < 1)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    u^8 * zoomWeight r ≤ zoomWeight (r*u) := by
  have h := Real.log_le_log (inv_pos.mpr hr)
    (inv_anti₀ (mul_pos hr hu) (mul_le_of_le_one_right hr.le hu1))
  have l := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr,h1⟩)
  rw [zoomWeight,zoomWeight,mul_pow,← mul_assoc,mul_comm (u^8)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le h 2) (by positivity)

theorem scaled_address_fit {N p : ℕ} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (small : r*u ≤ traceRadius) (mesh : 2/u ≤ resolution N r) :
    1 ≤ oddScale (r*u) N ∧ 2*oddAddress N (r*u) ≤ (ravelLattice g slope N p).val := by
  constructor
  · apply Nat.le_floor
    have h := (div_le_iff₀ hu).mp mesh
    unfold resolution at h
    push_cast
    linarith
  · rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    exact Nat.mul_le_mul_left _ ((address_fit (mul_pos hr hu) small).trans
      (le_mul_of_one_le_left (by omega) (by omega)))

theorem scaled_cutoff (hg : g.IsSimple) (hs : 0 < slope)
    {N p : ℕ → ℕ} {r : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (mesh : Tendsto (fun i => resolution (N i) (r i)) atTop atTop)
    (t : ℝ) (ht : 0 < t) :
    ∀ᶠ i in atTop, cooled (scaledLaw g hs (N i) (p i) (r i)) t ≤ (min (t/2) 1 ^ 8)⁻¹ := by
  let u := min (t/2) 1
  have hu : 0 < u := lt_min (half_pos ht) zero_lt_one
  have hu1 : u ≤ 1 := min_le_right _ _
  have hut : u < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have lim := scaled_address_limit (hr.mono fun _ h => h.1) mesh hu
  filter_upwards [hr,hN.eventually_ge_atTop 1,hN.eventually (envelope_exact hg hs),
    mesh.eventually_ge_atTop (2/u),lim.eventually (gt_mem_nhds hut)] with i ri hn env b h
  have ru := mul_pos ri.1 hu
  have small := (mul_le_of_le_one_right ri.1.le hu1).trans ri.2
  obtain ⟨j,fit⟩ := scaled_address_fit (g := g) (slope := slope) (p := p i) ri.1 hu small b
  have e := (scaledLaw_eq g hs hn ri.1 _ (by unfold oddAddress; omega) fit).1
  apply ((cooled_anti _ h.le).trans e).trans
  let f := ravelTraceSample g slope (traceNormalization g slope) (N i) (p i) (r i*u)
  have hf : 0 ≤ f := mul_nonneg (sq_nonneg _) (ravel_trace_positive hs.le _ _ _ j (by
    rw [show (ravelLattice g slope (N i) (p i)).val = _ from ravel_lattice_even slope _ _] at fit
    unfold oddAddress at fit
    omega))
  change zoomWeight (r i)*f ≤ (u^8)⁻¹
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (scaled_earlier ri.1 (ri.2.trans_lt radius_lt) hu hu1)
    hf).trans (env.1 _ _ ru small j)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.scaled_cutoff
