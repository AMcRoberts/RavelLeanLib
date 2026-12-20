import Foundations.Substitutions.WilsonTick.RavelTraceTime
import Foundations.Substitutions.WilsonTick.RavelTraceSmear

/-! # Trace states in the required order of Wilson refinement

The common mesh is fixed before the volume order. The Gram coefficients
are limits of finite Wilson moments with the original local insertion.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace ENNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

theorem wilson_trace_states (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ Gp : ℕ → ℝ → ℝ,
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) φ hφ
    WilsonRegularity C ∧
    (∀ p : ℕ, ∀ t : ℝ, 0 < t → t < (p : ℝ)+1 → ∀ j : ℕ → ℕ,
      Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => C.finiteMoment i p (fun _ : Fin 2 => RavelTraceToken.trace 1)
        ![(0 : Site (ravelLattice g slope (φ i) p)), tsite (ravelLattice g slope (φ i) p) (2*j i+1)])
        atTop (𝓝 (Gp p t : ℂ))) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ ρ : Measure ℝ, ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0,
        IsFiniteMeasureOnCompacts ρ ∧ TraceControlled ρ ∧
        (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
          Tendsto (fun i => (Gp (p (q i)) (s+t) : ℂ)) atTop
            (𝓝 ⟪traceState cut a,traceState cut b⟫_ℂ)) ∧
        (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 ≤ t,
          evolve hn b (traceState cut a) = traceState cut (add_pos_of_nonneg_of_pos b a)) ∧
        (∀ t : ℝ, ∀ b : 0 < t, let x := traceState cut (half_pos b)
          spectralSquare ρ t = zoomWeight t * ‖x - evolve hn b.le x‖^2) := by
  obtain ⟨φ,hφ,Gp,hm,vol⟩ := critical_trace_limits hg hs
  refine ⟨φ,hφ,Gp,refineWilsonMesh_regular (ravelTraceWilsonFamily_regular hs _) hφ,?_,?_⟩
  · intro p t ht fit j lim
    have a := (Complex.continuous_ofReal.tendsto _).comp (hm p t ht fit j lim)
    exact a.congr fun i => (ravelTraceWilsonFamily_two_point (g := g) slope
      (traceNormalization g slope) (φ i) p (2*j i+1)).symm
  intro p hp
  obtain ⟨q,hq,G,hv,cap,ρ,hc,hn,eq⟩ := vol p hp
  have cut : HasEnergyCutoffs ρ := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have pos (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply ge_of_tendsto (hv t ht)
    filter_upwards [(hp.comp hq).tendsto_atTop.eventually
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually_gt_atTop t)] with i hi
    let j := p (q i)
    have fit : t < (j:ℝ)+1 := by change t < (j:ℝ) at hi; linarith
    apply ge_of_tendsto (hm j t ht fit (fun n => oddScale t (φ n))
      ((oddScale_tendsto ht.le).comp hφ.tendsto_atTop))
    filter_upwards [hφ.tendsto_atTop.eventually (oddScale_eventually ht fit)] with n h
    exact mul_nonneg (sq_nonneg _) (ravel_trace_positive hs.le _ _ _ h.1 (by omega))
  have read (t : ℝ) (ht : 0 < t) : energyRead ρ t = G t := by
    rw [energyRead_eq cut ht,eq t ht,ENNReal.toReal_ofReal (pos t ht)]
  refine ⟨q,hq,ρ,cut,hn,hc,?_,?_,fun _ _ a b => evolve_trace hn cut a b,
    fun _ b => evolve_cut hn cut b⟩
  · intro t ht fit
    rw [read t ht]
    exact cap t ht fit
  · intro s t a b
    rw [traceState_gram,read _ (add_pos a b)]
    exact (Complex.continuous_ofReal.tendsto _).comp (hv _ (add_pos a b))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_trace_states
