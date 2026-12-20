import Foundations.Substitutions.WilsonTick.RavelClockConvergence

/-! # Smeared and placed Wilson trace limits on a common refinement

Both limits use the same critical family and the same volume order.
The point kernel is defined on the chosen countable spatial probes.
Identifying it with a continuous representative of the smeared density
would require additional spatial regularity.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α : Type*}

theorem joint_trace_limit [Countable α] (hg : g.IsSimple) (hs : 0 < slope)
    (x : α → Axis → ℝ) :
    let D := spatialSchedule g slope x
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ M : α × α → ℕ → ℝ → ℝ,
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) φ hφ
    WilsonRegularity C ∧
    (∀ a b p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
      Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => C.finiteMoment i p (fun _ : Fin 2 => RavelTraceToken.trace 1)
        ![(D b (φ i) p).val,(D a (φ i) p).val + tsite (ravelLattice g slope (φ i) p) (2*j i+1)])
        atTop (𝓝 (M (a,b) p t : ℂ))) ∧
    (∀ a (p : ℕ) d, d ≠ timeAxis → |x a d| < (p:ℝ)+1 → ∀ n : ℕ → ℕ,
      Tendsto (fun i => C.place i p ((D a (φ i) p).val + tsite _ (n i)) d)
        atTop (𝓝 (x a d))) ∧
    (∀ a p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
      Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => C.place i p ((D a (φ i) p).val + tsite _ (2*j i+1)) timeAxis)
        atTop (𝓝 t)) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ G : α × α → ℝ → ℝ,
      (∀ a t, 0 < t → Tendsto (fun i => M a (p (q i)) t) atTop (𝓝 (G a t))) ∧
      SpatialSector G ∧ ∃ H, TimePairConverges g slope φ hφ (p ∘ q) H := by
  intro D
  obtain ⟨φ,hφ,M,_,mesh,_,_,vol⟩ := wilson_spatial_reconstruction hg hs x
  obtain ⟨ψ,hψ,reg,lim⟩ := critical_pair_limits hg hs hφ
  refine ⟨φ ∘ ψ,hφ.comp hψ,M,reg,?_,?_,?_,?_⟩
  · intro a b p t ht j hj
    let E := separationSchedule D
    have fixed (c : α × α) (p : ℕ) (t : ℝ) (ht : t ∈ timeRange p) :
        Tendsto (fun i => shiftedSample E c ((φ ∘ ψ) i) p t) atTop (𝓝 (M c p t)) := by
      obtain ⟨u,v⟩ := c
      have f := (mesh u v p t ht _ ((oddScale_tendsto ht.1.le).comp hφ.tendsto_atTop)).comp
        hψ.tendsto_atTop
      have b := (Complex.continuous_re.tendsto _).comp f
      rw [Complex.ofReal_re] at b
      refine b.congr fun i => ?_
      have e := ravelTraceMoment_at_pair (g := g) slope (traceNormalization g slope)
        (φ (ψ i)) p (D v (φ (ψ i)) p).val ((D u (φ (ψ i)) p).val +
          tsite _ (2*oddScale t (φ (ψ i))+1))
      rw [add_sub_right_comm] at e
      exact (congrArg Complex.re e).trans (Complex.ofReal_re _)
    have h := spatial_moving E hg hs (hφ.comp hψ) fixed (a,b) p t ht j hj
    refine ((Complex.continuous_ofReal.tendsto _).comp h).congr fun i => ?_
    have e := ravelTraceMoment_at_pair (g := g) slope (traceNormalization g slope)
      (φ (ψ i)) p (D b (φ (ψ i)) p).val ((D a (φ (ψ i)) p).val + tsite _ (2*j i+1))
    rw [add_sub_right_comm] at e
    exact e.symm
  · exact fun a _ _ hi h n => spatial_coordinate_limit g slope x a hi h _ n (hφ.comp hψ)
  · exact fun a _ _ h j t => temporal_coordinate_limit g slope x a _ j (hφ.comp hψ) h t
  · intro p hp
    obtain ⟨q,hq,G,point,sector⟩ := vol p hp
    obtain ⟨r,hr,H,smear⟩ := lim (p ∘ q) (hp.comp hq)
    exact ⟨q ∘ r,hq.comp hr,G,fun a t ht => (point a t ht).comp hr.tendsto_atTop,sector,H,smear⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.joint_trace_limit
