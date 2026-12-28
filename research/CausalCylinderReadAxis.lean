import research.CausalCylinderMixedAxis
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)

local notation "G" => native B Q

open Hierarchy

def centered (n k : ℕ) : Points 2 :=
  WithLp.toLp 2 ![event 0 (-(sampleTime n / 2)),event (approach k) (sampleTime n / 2)]

theorem centered_limit (n : ℕ) :
    Tendsto (centered n) atTop (𝓝 (timePair (sampleTime n))) := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have eq : event 0 (-(sampleTime n / 2)) = timePair (sampleTime n) 0 := by
      ext j
      refine Fin.lastCases ?_ (fun l => ?_) j <;>
        simp only [event,Fin.snoc_last,Fin.snoc_castSucc,map_zero,timePair] ; rfl
    exact tendsto_const_nhds.congr (fun _ => eq.symm)
  have h := approach_zero.add_const (event 0 (sampleTime n / 2))
  rw [zero_add] at h
  have e : event 0 (sampleTime n / 2) = timePair (sampleTime n) 1 := by
    ext j
    refine Fin.lastCases ?_ (fun l => ?_) j <;>
      simp only [event,Fin.snoc_last,Fin.snoc_castSucc,map_zero,timePair,WithLp.ofLp_toLp] ; rfl
  rw [e] at h
  exact h.congr fun k => by rw [← e,← event_add,add_zero,zero_add];rfl

theorem centered_gap (n k : ℕ) (d : Axis) :
    axisGap (centered n k) d = axisGap (positions 0 (approach k) (2*n) 0) d := by
  change |event (approach k) (sampleTime n / 2) d - event 0 (-(sampleTime n / 2)) d| =
    |event (approach k) (-(times 0).val) d - event 0 (times (2*n)).val d|
  refine Fin.lastCases ?_ (fun j => ?_) d <;>
    simp only [event,Fin.snoc_last,Fin.snoc_castSucc]
  rw [show times (2*n) = probes n by simp [times],show times 0 = probes 0 by rfl,
    show sampleTime n/2 - -(sampleTime n/2) = sampleTime n by ring,
    show -(probes 0).val - (probes n).val = -sampleTime n by unfold sampleTime; ring,abs_neg]

theorem ordered {t : ℝ} (tp : 0 < t) :
    StrictMono fun i => time (timePair t i) := by
  intro i j lt
  have a : i = 0 := by omega
  have b : j = 1 := by omega
  subst i j
  exact (neg_neg_of_pos (half_pos tp)).trans (half_pos tp)

theorem open_generic : IsOpen {x | genericPair x} := by
  have e : {x | genericPair x} = ⋂ i, {x : Points 2 | 0 < axisGap x i} := by
    ext x
    simp [genericPair]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by unfold axisGap; fun_prop)


variable (hg : g.IsSimple) {C : WilsonFamily g} (T : Hierarchy C) (c : ℝ) (b : ℂ)

def Selected (S : Row g slope m o hm F) (T : Hierarchy C) (c : ℝ) (b : ℂ) : Prop :=
  T.correlation (some T.selected) (traceTags T 2) =ᵐ[volume]
    fun x => (c:ℂ)^2 * S.kernel x + b

theorem selected_value (h : Selected S T c b) (recon : T.Reconstructed)
    {x : Points 2} (hx : genericPair x) :
    T.correlation (some T.selected) (traceTags T 2) x = (c:ℂ)^2 * S.kernel x + b := by
  have ct := (recon.smooth (some T.selected) (traceTags T 2)).continuousOn
  have eq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae h) open_generic
    (ct.mono (fun _ hx => separated hx))
    ((continuousOn_const.mul S.pair.localRead.cont).add continuousOn_const)
  exact eq hx

include hs hg in
theorem axis_samples (h : Selected S T c b) (recon : T.Reconstructed) (n : ℕ) :
    T.traceTwo (sampleTime n) = (c:ℂ)^2 *
      ((Source.observed B Q hg hs (sampleTime n) + Source.stationaryWeight B Q hg hs : ℝ):ℂ) + b := by
  have sep : timePair (sampleTime n) ∈ WilsonFamily.separated 2 :=
    fun i j eq => (ordered (sampleTime_pos n)).injective (congrArg time eq)
  have ct := (recon.smooth (some T.selected) (traceTags T 2)).continuousOn.continuousAt
    ((WilsonFamily.separated 2).isOpen.mem_nhds sep)
  refine tendsto_nhds_unique (ct.tendsto.comp (centered_limit n))
    ((((sample_limit B Q hs hg n).const_mul ((c:ℂ)^2)).add_const b).congr fun k => ?_)
  have gen : genericPair (centered n k) := by
    intro d
    rw [centered_gap]
    exact generic_approach (2*n) 0 k d
  have eq := S.pair.symmetry _ (centered n k) (generic_approach (2*n) 0 k)
    (Equiv.refl _) (centered_gap n k)
  rw [Function.comp_apply,selected_value T c b h recon gen,eq]


theorem analytic_axis (z : ℂ) :
    DifferentiableOn ℂ (fun w => timeTube (Source.restore (Source.marginal B Q hg hs)) (Assembly.ray w) + z)
      rightHalf := by
  let μ := Source.restore (Source.marginal B Q hg hs)
  have sub : μ ≤ S.spectrum := by
    rw [← Source.spectrum B Q hg hs]
    exact le_trans (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)
  have zero : μ (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  have cuts : HasEnergyCutoffs μ := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  exact ((timeTube_analytic zero cuts).comp ray_diff ray_inside).add_const _

theorem ray_real (μ : Measure ℝ) (t : ℝ) :
    timeTube μ (Assembly.ray t) = (energyRead μ t : ℂ) := by
  have e : Assembly.ray t = ![((-(t/2):ℝ):ℂ)*Complex.I,((t/2:ℝ):ℂ)*Complex.I] := by
    unfold Assembly.ray
    push_cast
    rfl
  rw [e,timeTube_root,sub_neg_eq_add,add_halves]

theorem trace_root (recon : T.Reconstructed) {t : ℝ} (tp : 0 < t) :
    T.continuation (traceTags T 2) (Assembly.ray t) 0 = T.traceTwo t := by
  have e := recon.root (traceTags T 2) (timePair t) (ordered tp)
  rwa [ray_times,ray_space] at e

theorem read_axis (h : Selected S T c b) (recon : T.Reconstructed) {t : ℝ} (tp : 0 < t) :
    T.traceTwo t = (c:ℂ)^2 *
      ((Source.observed B Q hg hs t + Source.stationaryWeight B Q hg hs : ℝ):ℂ) + b := by
  let μ := Source.restore (Source.marginal B Q hg hs)
  let f := fun z => T.continuation (traceTags T 2) (Assembly.ray z) 0
  let k := fun z => (c:ℂ)^2 * (timeTube μ (Assembly.ray z) + (Source.stationaryWeight B Q hg hs:ℂ)) + b
  have df : DifferentiableOn ℂ f rightHalf :=
    (recon.analytic (traceTags T 2) 0).comp ray_diff ray_inside
  have dk : DifferentiableOn ℂ k rightHalf :=
    ((analytic_axis B Q hs hg _).const_mul _).add_const _
  have eq (n : ℕ) : f (Assembly.point n) = k (Assembly.point n) := by
    unfold f k Assembly.point
    rw [ray_real,trace_root T recon (sampleTime_pos n),axis_samples B Q hs hg T c b h recon,
      Complex.ofReal_add]
    rfl
  have ht := uniqueness df dk eq (show (t:ℂ) ∈ rightHalf by simpa [rightHalf] using tp)
  unfold f k at ht
  rw [ray_real,trace_root T recon tp] at ht
  rw [ht,Complex.ofReal_add]
  rfl

theorem trace_from_pairs (h : Selected S T c b) (recon : T.Reconstructed)
    (center : Wick.Centered T)
    (uv : UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g)) :
    T.TraceTest := by
  refine (Wick.trace_test_iff hg T).mpr ⟨center,?_⟩
  let k : ℂ := (c:ℂ)^2 * Source.stationaryWeight B Q hg hs + b
  have steady := ((Complex.continuous_ofReal.tendsto _).comp (Source.constant_limit 1)).mul_const k
  rw [Complex.ofReal_zero,zero_mul] at steady
  have lim := ((Complex.continuous_ofReal.tendsto _).comp uv).add steady
  rw [add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [read_axis B Q hs hg T c b h recon (show 0 < t from ht),Complex.real_smul]
  change ((zoomWeight t * (c^2 * Source.observed B Q hg hs t):ℝ):ℂ) +
    ((zoomWeight t * 1:ℝ):ℂ) * k = (zoomWeight t:ℂ) * _
  unfold k
  push_cast
  ring

#print axioms read_axis
#print axioms trace_from_pairs

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

