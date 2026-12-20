import Foundations.Substitutions.WilsonTick.RavelTraceEnvelope

/-! # Compactness of the critically normalized native trace -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def traceCap (s : ℝ) := ((zoomWeight (min s traceRadius))⁻¹).toNNReal

theorem traceCap_eq {s : ℝ} (hs : 0 < s) :
    (traceCap s : ℝ) = (zoomWeight (min s traceRadius))⁻¹ := by
  have hp := zoomWeight_pos (lt_min hs radius_pos) ((min_le_right s _).trans_lt radius_lt)
  exact Real.coe_toNNReal _ (inv_nonneg.mpr hp.le)

theorem envelope_cutoff (hg : g.IsSimple) (hs : 0 < slope) :
    RavelTraceCutoffBound g slope (traceNormalization g slope) traceCap := by
  intro s h0
  let r := min s traceRadius
  have hr : 0 < r := lt_min h0 radius_pos
  have hr1 : r < 1 := (min_le_right _ _).trans_lt radius_lt
  let p₀ := ⌊s⌋₊
  have h₀ : s < (p₀ : ℝ)+1 := Nat.lt_floor_add_one s
  filter_upwards [envelope_exact hg hs,oddScale_eventually h0 h₀,
    oddScale_eventually hr (p := 0) (by simpa using hr1)] with N h a b
  intro p hp
  have hpp : p₀ ≤ p := Nat.lt_succ_iff.mp ((Nat.floor_lt h0.le).mpr (by push_cast; exact hp))
  have hidx : oddScale r N ≤ oddScale s N :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by norm_num))
  have fit := a.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hpp))
  apply (mul_le_mul_of_nonneg_left (ravel_trace_antitone (g := g) hs.le N p _ _ b.1 hidx fit)
    (sq_nonneg (traceNormalization g slope N))).trans
  rw [traceCap_eq h0,← one_div,le_div_iff₀ (zoomWeight_pos hr hr1),mul_comm]
  exact h.1 p r hr (min_le_right _ _) b.1

theorem critical_trace_limits (hg : g.IsSimple) (hs : 0 < slope) :
    let Z := traceNormalization g slope
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Gp : ℕ → ℝ → ℝ,
      TraceMeshLimitsAlong g slope Z φ Gp ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : ℝ → ℝ,
        (∀ t : ℝ, 0 < t → Tendsto (fun n => Gp (p (q n)) t) atTop (𝓝 (G t))) ∧
        (∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * G t ≤ 1) ∧
        ∃ ρ : Measure ℝ, IsFiniteMeasureOnCompacts ρ ∧ ρ (Iio 0) = 0 ∧
          ∀ t, 0 < t → (∫⁻ E, ENNReal.ofReal (Real.exp (-t * E)) ∂ρ) =
            ENNReal.ofReal (G t) := by
  intro Z
  obtain ⟨φ,hφ,Gp,hm,vol⟩ := ravel_trace_laplace_of_cutoff_bound hs.le (envelope_cutoff hg hs)
  refine ⟨φ,hφ,Gp,hm,fun p hp => ?_⟩
  obtain ⟨q,hq,G,hg',hρ⟩ := vol p hp
  refine ⟨q,hq,G,hg',?_,hρ⟩
  intro t ht tr
  have lt : ∀ j : ℕ, t < (j:ℝ)+1 := fun j => by
    linarith [tr.trans_lt radius_lt,Nat.cast_nonneg (α := ℝ) j]
  apply le_of_tendsto ((hg' t ht).const_mul _) (Eventually.of_forall fun i => ?_)
  let j := p (q i)
  have l := hm j t ht (lt j) (fun k => oddScale t (φ k))
    ((oddScale_tendsto ht.le).comp hφ.tendsto_atTop)
  apply le_of_tendsto (l.const_mul _)
  filter_upwards [hφ.tendsto_atTop.eventually (envelope_exact hg hs),
    hφ.tendsto_atTop.eventually (oddScale_eventually ht (lt j))] with k hk fit
  exact hk.1 j t ht tr fit.1

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.critical_trace_limits
