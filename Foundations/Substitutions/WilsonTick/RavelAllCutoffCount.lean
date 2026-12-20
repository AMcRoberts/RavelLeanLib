import Foundations.Substitutions.WilsonTick.RavelCloverLatticeBand
import Foundations.Substitutions.WilsonTick.RavelWilsonTraceScale

/-! # A common count estimate at every cutoff up to the inverse mesh -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Set Topology YangMills
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

private theorem count_from_time (μ : FiniteMeasure TraceEnergyCoordinate)
    {R t : ℝ} (ht : 0 < t) (hR : t*R ≤ 3) :
    (traceEnergyMeasure μ).real (Icc 0 R) * Real.exp (-3) ≤ cooled μ t := by
  obtain ⟨hc,_,cut,h⟩ := finite_energy_read μ
  rw [← h t ht]
  have low (E : ℝ) (he : E ∈ Icc 0 R) : Real.exp (-3) ≤ Real.exp (-t*E) := by
    rw [neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_left he.2 ht.le).trans hR))
  have hi := energyRead_integrable cut ht
  exact (setIntegral_ge_of_const_le measurableSet_Icc isCompact_Icc.measure_lt_top.ne low
    hi.integrableOn).trans (setIntegral_le_integral hi (Eventually.of_forall fun _ => Real.exp_nonneg _))

theorem all_cutoff_count (hg : g.IsSimple) (hs : 0 < slope) :
    ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (R : ℝ), 4 ≤ R → 2/R ≤ traceRadius → R ≤ (N:ℝ)+2 →
      zoomWeight (2/R) * wilsonCount g hs.le (traceNormalization g slope) N p R ≤ Real.exp 3 := by
  filter_upwards [envelope_exact hg hs,eventually_ge_atTop (1:ℕ)] with N env hn p R hR small fit
  let D := (N:ℝ)+2
  let r := 2/R
  let j := oddScale r N
  let n := 2*j+1
  let Z := traceNormalization g slope
  have dp : 0 < D := by unfold D; positivity
  have rp : 0 < R := by linarith
  have r0 : 0 < r := by unfold r; positivity
  have eq : r*D/2 = D/R := by unfold r; ring
  have lo : 1 ≤ j := by
    change 1 ≤ ⌊r*D/2⌋₊
    rw [eq]
    exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div rp).mpr fit)
  have hi : (j:ℝ) ≤ D/R := by
    rw [← eq]
    exact Nat.floor_le (by positivity)
  have nn : (n:ℝ) * R ≤ 3*D := by
    unfold n
    push_cast
    have h : R ≤ D := fit
    linarith [(le_div_iff₀ rp).mp hi]
  have nd : n ≤ N+2 := by
    have h : (n:ℝ) ≤ D := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    unfold D at h
    exact_mod_cast h
  have inside : 2*n ≤ (ravelLattice g slope N p).val := by
    rw [ravel_lattice_even]
    exact Nat.mul_le_mul_left 2 (nd.trans (le_mul_of_one_le_left (by omega) (by omega)))
  have low : 3 ≤ n := by unfold n; omega
  have hp : 0 < wilsonTime N n := by unfold wilsonTime; positivity
  have time : wilsonTime N n * R ≤ 3 := by
    change (n:ℝ)*D⁻¹*R ≤ 3
    rwa [mul_right_comm,← div_eq_mul_inv,div_le_iff₀ dp]
  have pay := (count_from_time (spectralLaw g hs.le Z N p) hp time).trans
    (spectralLaw_bounds (g := g) hs.le Z hn low inside).1
  have e := (mul_le_mul_of_nonneg_left pay (zoomWeight_pos r0 (small.trans_lt radius_lt)).le).trans
    (env.1 p r r0 small lo)
  rw [← mul_assoc,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul] at e
  exact e

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.all_cutoff_count
