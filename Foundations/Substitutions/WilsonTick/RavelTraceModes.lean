import Foundations.Substitutions.WilsonTick.RavelTangentMoments

/-! # The possible locations of a normalized trace maximum -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Set Topology
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def DimensionFourScale (g : GaugeGroup) (slope : ℝ) : Prop :=
  ∃ c > 0, ∀ᶠ i : ℕ in atTop, c * ((i:ℝ)+2)^8 ≤ traceNormalization g slope i ^ 2

def PhysicalTraceSignal (g : GaugeGroup) (slope : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ traceRadius ∧ ∃ c > 0, ∃ᶠ i : ℕ in atTop, ∃ p : ℕ,
    c ≤ ravelTraceSample g slope (traceNormalization g slope) i p t

def TangentTraceSignal (g : GaugeGroup) (slope : ℝ) (hs : 0 < slope) : Prop :=
  ∃ (N p : ℕ → ℕ) (r : ℕ → ℝ) (ρ : Measure ℝ), StrictMono N ∧
    (∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius) ∧ Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun i => resolution (N i) (r i)) atTop atTop ∧
    PeakLimit g slope hs N p r ρ ∧ TraceTouch ρ ∧
    (∀ t : ℝ, 0 < t →
      Tendsto (fun i => scaledTrace g slope (N i) (p i) (r i) (oddAddress (N i) (r i*t)))
        atTop (𝓝 (energyRead ρ t))) ∧
    (∫ E, E * Real.exp (-E) ∂ρ) = 8 ∧
    (∫ E, (E-8)^2 * Real.exp (-E) ∂ρ) ≤ 8 ∧
    (1/2 ≤ ∫ E in Icc (4:ℝ) 12, Real.exp (-E) ∂ρ) ∧
    (∀ t : ℝ, 0 < t → Real.exp (-12*t)/2 ≤ energyRead ρ t)

theorem physical_of_radius (hs : 0 < slope) {N p : ℕ → ℕ} {r : ℕ → ℝ}
    (hN : StrictMono N) (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ traceRadius)
    (peak : Tendsto (fun i => peakValue g slope (N i) (p i) (r i)) atTop (𝓝 1))
    (h : ¬ Tendsto r atTop (𝓝 0)) : PhysicalTraceSignal g slope := by
  have ex : ∃ t > 0, ∃ᶠ i in atTop, t ≤ r i := by
    by_contra! h'
    apply h
    apply tendsto_order.mpr
    exact ⟨fun _ hb => hr.mono (fun _ hi => hb.trans hi.1),fun t ht => by
      simpa only [not_frequently,not_le] using h' t ht⟩
  obtain ⟨t,ht,ft⟩ := ex
  have tr : t ≤ traceRadius := by
    obtain ⟨_,lo,hi⟩ := (ft.and_eventually hr).exists
    exact lo.trans hi.2
  have w := zoomWeight_pos radius_pos radius_lt
  refine ⟨t,ht,tr,(1/2)/zoomWeight traceRadius,by positivity,?_⟩
  have idx := hN.tendsto_atTop.eventually
    (oddScale_eventually ht (p := 0) (by simpa using tr.trans_lt radius_lt))
  have big := peak.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  have freq := ((ft.and_eventually hr).and_eventually (idx.and big)).mono
    (q := fun i => ∃ p' : ℕ, (1/2)/zoomWeight traceRadius ≤
      ravelTraceSample g slope (traceNormalization g slope) (N i) p' t) (by
      rintro i ⟨⟨le,ri⟩,fit,pk⟩
      refine ⟨p i,?_⟩
      rw [div_le_iff₀ w,mul_comm]
      apply pk.le.trans
      have hidx : oddScale t (N i) ≤ oddScale (r i) (N i) := Nat.floor_le_floor (by gcongr)
      have hi := address_fit (N := N i) ri.1 ri.2
      have down := ravel_trace_antitone (g := g) hs.le (N i) (p i) _ _ fit.1 hidx
        (hi.trans (le_mul_of_one_le_left (by omega) (by omega)))
      have pr := zoomWeight_pos ri.1 (ri.2.trans_lt radius_lt)
      have pn := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1/2).trans pk) pr.le
      exact mul_le_mul (zoomWeight_mono ri.1 ri.2 le_rfl)
        (mul_le_mul_of_nonneg_left down (sq_nonneg _)) pn.le w.le)
  exact hN.tendsto_atTop.frequently freq

theorem trace_modes (hg : g.IsSimple) (hs : 0 < slope) :
    DimensionFourScale g slope ∨ PhysicalTraceSignal g slope ∨ TangentTraceSignal g slope hs := by
  rcases wilson_scale_alternative hg hs with a|⟨N,p,r,ρ,mono,hr,mesh,peak,L,_,_,sharp⟩
  · exact Or.inl a
  by_cases h : Tendsto r atTop (𝓝 0)
  · have t : TraceTouch ρ := ⟨L.supported,L.cut,(sharp h).1,(sharp h).2⟩
    exact Or.inr (Or.inr ⟨N,p,r,ρ,mono,hr,h,mesh,L,t,
      fun _ ht => L.scaled_read mono.tendsto_atTop hr mesh h ht,
      t.mean_eight,t.variance_bound,t.middle_mass,fun _ ht => t.positive_all ht⟩)
  · exact Or.inr (Or.inl (physical_of_radius hs mono hr peak h))

/-- A cutoff estimate stated solely in terms of the original lattice law.
It covers every odd separation in the short-distance range at once. -/
def NativeTraceBound (g : GaugeGroup) (slope : ℝ) : Prop :=
  ∃ K > 0, ∀ᶠ N : ℕ in atTop, ∀ p j : ℕ, 1 ≤ j →
    ((2*j+1:ℕ):ℝ) ≤ traceRadius * ((N:ℝ)+2) →
      ((2*j+1:ℕ):ℝ)^8 * Real.log (((N:ℝ)+2) / ((2*j+1:ℕ):ℝ))^2 *
        ravelTwoPoint g slope N p (2*j+1) ≤ K

theorem native_of_dimension (hg : g.IsSimple) (hs : 0 < slope)
    (h : DimensionFourScale g slope) : NativeTraceBound g slope := by
  obtain ⟨c,hc,z⟩ := h
  refine ⟨1/c,by positivity,?_⟩
  filter_upwards [z,envelope_exact hg hs] with N hn e
  intro p j hj fit
  let D := (N:ℝ)+2
  let n := 2*j+1
  let r := (n:ℝ)/D
  have dp : 0 < D := by unfold D; positivity
  have np : 0 < (n:ℝ) := by unfold n; positivity
  have hr : 0 < r := div_pos np dp
  have rt : r ≤ traceRadius := (div_le_iff₀ dp).mpr fit
  have eq : oddScale r N = j := by
    change ⌊r * D / 2⌋₊ = j
    rw [show r * D = (n:ℝ) from div_mul_cancel₀ _ dp.ne']
    rw [Nat.floor_eq_iff (by positivity : 0 ≤ (n:ℝ)/2)]
    unfold n
    push_cast
    constructor <;> linarith
  have hpeak := e.1 p r hr rt (by omega)
  unfold ravelTraceSample at hpeak
  rw [eq] at hpeak
  have fit' : 2*j+1 ≤ N+2 := by
    exact_mod_cast fit.trans (mul_le_of_le_one_left dp.le radius_lt.le)
  have pos := ravel_trace_positive (g := g) hs.le N p j hj
    (by nlinarith)
  have pay := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn pos)
    (zoomWeight_pos hr (rt.trans_lt radius_lt)).le).trans hpeak
  rw [le_div_iff₀ hc]
  apply le_trans _ pay
  change ((n:ℝ)^8 * Real.log (D/n)^2 * _)*c ≤ zoomWeight r * (c*D^8 * _)
  rw [zoomWeight,show r⁻¹ = D/n by unfold r; rw [inv_div]]
  unfold r
  field_simp
  exact le_rfl

theorem native_or_retained (hg : g.IsSimple) (hs : 0 < slope) :
    NativeTraceBound g slope ∨ PhysicalTraceSignal g slope ∨ TangentTraceSignal g slope hs :=
  (trace_modes hg hs).imp_left (native_of_dimension hg hs)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.native_or_retained
