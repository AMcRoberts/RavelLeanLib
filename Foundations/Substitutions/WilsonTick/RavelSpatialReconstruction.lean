import Foundations.Substitutions.WilsonTick.RavelSpatialPlacement

/-! # Wilson two-point reconstruction for countably many spatial probes

The mesh choice precedes the volume order. All placements, signed finite
packets and mixed times are evaluated on the same pair of refinements.
This theorem concerns positive time separations. Spatial continuity and
the extension to all smeared field products are separate requirements.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace NNReal
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α : Type*}

def SpatialSector (G : α × α → ℝ → ℝ) : Prop :=
  ∃ K : TraceGram α, ∃ T : K.TimeLaw,
    (∀ x : K.Space, Continuous (fun t => T.op t x)) ∧
    (∀ s t : ℝ≥0, ∀ x, T.op (s+t) x = T.op s (T.op t x)) ∧
    (∀ t : ℝ≥0, ∀ x, ‖T.op t x‖ ≤ ‖x‖ ∧ 0 ≤ (⟪x,T.op t x⟫_ℂ).re) ∧
    (∀ t : ℝ≥0, ∀ x y, ⟪T.op t x,y⟫_ℂ = ⟪x,T.op t y⟫_ℂ) ∧
    (∀ t : ℝ≥0, ∀ i, T.op t (K.state i) = K.state (later t i)) ∧
    (∀ a b : α, ∀ s t : ℝ, ∀ u : 0 < s, ∀ v : 0 < t,
      ⟪K.state (a,⟨s,u⟩),K.state (b,⟨t,v⟩)⟫_ℂ = (G (a,b) (s+t) : ℂ)) ∧
    (∀ a b, MixedTimeBoundary (G (a,b))) ∧
    ∀ k : ℕ, ∀ u : Fin k → α, ∀ w : Fin k → ℝ, PacketBoundary u w G

theorem wilson_spatial_reconstruction [Countable α] (hg : g.IsSimple) (hs : 0 < slope)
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
      SpatialSector G := by
  intro D
  obtain ⟨φ,hφ,M,reg,mesh,vol⟩ := wilson_spatial_boundary hg hs D
  refine ⟨φ,hφ,M,reg,mesh,fun a _ _ hi h n => spatial_coordinate_limit g slope x a hi h φ n hφ,
    fun a _ _ h j lim => temporal_coordinate_limit g slope x a φ j hφ h lim,fun p hp => ?_⟩
  obtain ⟨q,hq,G,L,c,b⟩ := vol p hp
  let T := L.timeLaw hs
  exact ⟨q,hq,G,L.volume,L.gram hs,T,L.strong hs c,T.op_add,
    fun t y => ⟨T.op_bound t y,T.op_positive t y⟩,T.op_symm,T.op_state,
    fun a b _ _ ha hb => L.state_pair hs a b ha hb,L.mixed hg hs,b⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_spatial_reconstruction
