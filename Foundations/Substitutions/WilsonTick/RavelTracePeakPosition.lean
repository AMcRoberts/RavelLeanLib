import Foundations.Substitutions.WilsonTick.RavelWilsonActiveBand

/-! # Where the finite Wilson envelope places its nonzero signal -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set
noncomputable section

def fixedRadius := min (traceRadius / 2) (1/4)

theorem fixedRadius_pos : 0 < fixedRadius :=
  lt_min (half_pos radius_pos) (by norm_num)

theorem fixedRadius_small : fixedRadius ≤ traceRadius :=
  (min_le_left _ _).trans (half_le_self radius_pos.le)

variable {g : GaugeGroup} {slope : ℝ}

theorem wilson_peak_position (hg : g.IsSimple) (hs : 0 < slope) :
    let Z := traceNormalization g slope
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ traceRadius ∧
      1/2 < zoomWeight r * ravelTraceSample g slope Z N p r ∧
      ((oddAddress N r = 3 ∧ r*((N:ℝ)+2) < 4) ∨
       (fixedRadius ≤ r ∧ 1/2 < zoomWeight traceRadius *
          ravelTraceSample g slope Z N p fixedRadius) ∨
       (2 ≤ oddScale r N ∧ r < fixedRadius ∧
          let L := (ravelLattice g slope N p).val
          ∃ d : ℕ, ∃ E w : Fin d → ℝ, (∀ i, 0 ≤ E i) ∧ (∀ i, 0 ≤ w i) ∧
            (∀ n : ℕ, 3 ≤ n → n+3 ≤ L →
              Z N ^ 2 * ravelTwoPoint g slope N p n =
                ∑ i, w i * periodMode L ((N:ℝ)+2)⁻¹ (E i) n) ∧
            1/8 ≤ zoomWeight r * bandRead E w L N r)) := by
  intro Z
  obtain ⟨K,_,hc⟩ := envelope_control hg hs
  filter_upwards [envelope_exact hg hs, hc, ravel_trace_strict hg hs,
    ravel_window_retention hg hs,
    oddScale_eventually fixedRadius_pos (p := 0)
      (by simpa using fixedRadius_small.trans_lt radius_lt)] with N he hc' hstrict hw hf
  obtain ⟨p,r,hr,hr',hj,peak⟩ := he.2 (1/2) (by norm_num)
  refine ⟨p,r,hr,hr',peak,?_⟩
  rcases hj.eq_or_lt with first|later
  · left
    refine ⟨by unfold oddAddress; omega,?_⟩
    have b := Nat.lt_floor_add_one (r * ((N:ℝ)+2) / 2)
    rw [← show ⌊r * ((N:ℝ)+2) / 2⌋₊ = oddScale r N from rfl] at first
    rw [← first,Nat.cast_one] at b
    linarith
  right
  let L := (ravelLattice g slope N p).val
  have len : 2*(N+2) ≤ L := by
    unfold L
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    nlinarith
  rcases le_or_gt fixedRadius r with big|small
  · refine Or.inl ⟨big,peak.trans_le ?_⟩
    have idx : oddScale fixedRadius N ≤ oddScale r N :=
      Nat.floor_le_floor (by gcongr)
    have fit := address_fit (N := N) hr hr'
    have down := ravel_trace_antitone (g := g) hs.le N p _ _ hf.1 idx
      (fit.trans (le_mul_of_one_le_left (by omega) (by omega)))
    have wr := zoomWeight_pos hr (hr'.trans_lt radius_lt)
    have pp := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/2).trans peak) wr.le
    exact mul_le_mul (zoomWeight_mono hr hr' le_rfl)
      (mul_le_mul_of_nonneg_left down (sq_nonneg (Z N))) pp.le
        (zoomWeight_pos radius_pos radius_lt).le
  refine Or.inr ⟨later,small,?_⟩
  have hz : 0 < Z N := hc'.2.2.1
  obtain ⟨d,E,w,ee,ww,eq,_⟩ := hw p (Z N) hz.ne'
  refine ⟨d,E,w,ee,ww,eq,?_⟩
  have hs₂ : 2*r ≤ traceRadius := by
    linarith [small.trans_le (min_le_left (traceRadius/2) (1/4))]
  have hs₄ : 4*r ≤ 1 := by
    linarith [small.trans_le (min_le_right (traceRadius/2) (1/4))]
  obtain ⟨lo,st,tu,_,_⟩ := address_gaps hr later
  have hfit := address_fit (N := N) hr hr'
  have b : oddAddress N (r/2)+2 ≤ L := by omega
  apply resolved_peak hr hs₂ hs₄ later len E w ee ww
    (fun j => Z N ^ 2 * ravelTwoPoint g slope N p j) eq _ peak
  · exact he.1 p _ (half_pos hr) ((half_le_self hr.le).trans hr')
      (by unfold oddAddress at lo; omega)
  · exact he.1 p _ (by positivity) hs₂ (by unfold oddAddress at *; omega)
  · exact mul_pos (pow_pos hz _) (hstrict p _ (by omega) b).1

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_peak_position
