import Foundations.Substitutions.WilsonTick.RavelPacketLaw

/-! # The time boundary of signed packets on one spatially indexed Wilson limit -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped ENNReal InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {α ι : Type*} [Fintype ι]
  {D : SiteSchedule g slope α} {m o : ℕ → ℕ} {F : α × α → ℕ → ℝ → ℝ}
  {G : α × α → ℝ → ℝ}

def PacketBoundary (u : ι → α) (w : ι → ℝ) (G : α × α → ℝ → ℝ) : Prop :=
  ∃ ρ : Measure ℝ, ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0,
    IsFiniteMeasureOnCompacts ρ ∧ ρ.HasTemperateGrowth ∧
    (∀ t : ℝ, 0 < t → packetValue u w (fun a => G a t) = energyRead ρ t) ∧
    (∀ t : ℝ, 0 < t → t ≤ traceRadius → zoomWeight t * energyRead ρ t ≤ packetSize w) ∧
    DifferentiableOn ℂ (timeTube ρ) (Hierarchy.orderedTube 2) ∧
    (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 < t,
      timeTube ρ ![-(s:ℂ)*Complex.I,(t:ℂ)*Complex.I] =
        ⟪traceState cut a,traceState cut b⟫_ℂ) ∧
    (∀ s t : ℝ, ∀ a : 0 < s, ∀ b : 0 ≤ t,
      evolve hn b (traceState cut a) = traceState cut (add_pos_of_nonneg_of_pos b a)) ∧
    ∃ B : SchwartzMap ℝ ℂ →L[ℂ] ℂ, ∀ f : SchwartzMap ℝ ℂ,
      B f = timeBoundary ρ f ∧
      Tendsto (fun h => ∫ x, timeTube ρ (timeTestPair h x) * f x) (𝓝[>] 0) (𝓝 (B f))

theorem SpatialFamily.boundary (L : SpatialFamily D m o F G) (hg : g.IsSimple)
    (hs : 0 < slope) (u : ι → α) (w : ι → ℝ) : PacketBoundary u w G := by
  let A := fun t => packetValue u w (fun a => G a t)
  have non (t : ℝ) (ht : 0 < t) : 0 ≤ A t := (L.packet_order u w hs ht le_rfl).1
  have down : AntitoneOn A (Ioi 0) := fun _ ht _ _ le => (L.packet_order u w hs ht le).2
  have hankel (s h : ℝ) (hp : 0 < s) (hh : 0 < h) :
      HankelPositive (fun n => A (s + (n:ℝ)*h)) := by
    intro n k v
    let t (i : Fin k) := (s + (n : ℝ)*h)/2 + (i.val:ℝ)*h
    have pos (i : Fin k) : 0 < t i := by dsimp [t]; positivity
    have e := packet_hankel_limit (G := A)
      (Gp := fun p t => packetValue u w (fun a => F a p t))
      hs.le (packetAt D u w) L.meshMono.tendsto_atTop L.volumeMono.tendsto_atTop
      (L.mesh_packet u w) (L.volume_packet u w) t v pos
    have eq (i j : Fin k) : t i + t j = s + ((n + i.val + j.val : ℕ) : ℝ) * h := by
      dsimp [t]
      push_cast
      ring
    simpa only [eq] using e
  obtain ⟨ρ,hc,hn,eq⟩ := trace_kernel_laplace_measure A non down hankel
  have cut : HasEnergyCutoffs ρ := by
    intro t ht
    rw [eq t ht]
    exact ENNReal.ofReal_lt_top
  have read (t : ℝ) (ht : 0 < t) : A t = energyRead ρ t := by
    rw [energyRead_eq cut ht,eq t ht,ENNReal.toReal_ofReal (non t ht)]
  have cap (t : ℝ) (ht : 0 < t) (fit : t ≤ traceRadius) :
      zoomWeight t * energyRead ρ t ≤ packetSize w := by
    rw [← read t ht]
    exact L.packet_cap u w hg hs ht fit
  have temp := trace_temperate_scaled cut cap
  refine ⟨ρ,cut,hn,hc,temp,read,cap,timeTube_analytic hn cut,?_,
    fun _ _ a b => evolve_trace hn cut a b,boundaryFunctional ρ,fun f => ⟨rfl,?_⟩⟩
  · intro s t a b
    rw [traceState_gram,← Complex.ofReal_neg,timeTube_root,sub_neg_eq_add,add_comm t s]
  · simp_rw [timeTestPair_eq]
    exact time_boundary_of_temperate hn cut f

theorem wilson_spatial_boundary [Countable α] (hg : g.IsSimple) (hs : 0 < slope)
    (D : SiteSchedule g slope α) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ M : α × α → ℕ → ℝ → ℝ,
    let C := refineWilsonMesh (ravelTraceWilsonFamily g slope (traceNormalization g slope)) φ hφ
    WilsonRegularity C ∧
    (∀ a b p t, t ∈ timeRange p → ∀ j : ℕ → ℕ,
      Tendsto (fun i => oddTraceTime (φ i) (j i)) atTop (𝓝 t) →
      Tendsto (fun i => C.finiteMoment i p (fun _ : Fin 2 => RavelTraceToken.trace 1)
        ![(D b (φ i) p).val,(D a (φ i) p).val + tsite (ravelLattice g slope (φ i) p) (2*j i+1)])
        atTop (𝓝 (M (a,b) p t : ℂ))) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ H : α × α → ℝ → ℝ,
      SpatialFamily D φ (p ∘ q) M H ∧
      (∀ a, ContinuousOn (H a) (Ioi 0)) ∧
      ∀ k : ℕ, ∀ u : Fin k → α, ∀ w : Fin k → ℝ, PacketBoundary u w H := by
  obtain ⟨φ,hφ,M,mesh,vol⟩ := spatial_limits (separationSchedule D) hg hs
    (strictMono_id : StrictMono (id : ℕ → ℕ))
  refine ⟨φ,hφ,M,refineWilsonMesh_regular (ravelTraceWilsonFamily_regular hs _) hφ,?_,?_⟩
  · intro a b p t ht j lim
    have v := (Complex.continuous_ofReal.tendsto _).comp (mesh (a,b) p t ht j lim)
    refine v.congr fun i => ?_
    have e := ravelTraceMoment_at_pair (g := g) slope (traceNormalization g slope) (φ i) p
      (D b (φ i) p).val ((D a (φ i) p).val + tsite _ (2*j i+1))
    rw [add_sub_right_comm] at e
    exact e.symm
  · intro p hp
    obtain ⟨q,hq,H,c,v⟩ := vol p hp
    have L : SpatialFamily D φ (p ∘ q) M H := ⟨hφ,hp.comp hq,mesh,v⟩
    exact ⟨q,hq,H,L,c,fun _ u w => L.boundary hg hs u w⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.wilson_spatial_boundary
