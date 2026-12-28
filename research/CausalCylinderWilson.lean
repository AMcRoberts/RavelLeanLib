import research.CausalCylinder
import Foundations.Substitutions.WilsonTick.RavelCloverNativeWholeSource
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVMaximum
import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVIdentification

/-! Compare the observer response to the selected Wilson insertion.
The two component indices retain their own face and corner translations. -/
namespace NativePisotInterface.Singular.Past
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open scoped Classical
noncomputable section

namespace Wilson
variable {g : GaugeGroup} {l : ℕ+}

def site (x : Site l) (a : CellIndex g) :=
  cornerBase x a.1 a.2.1 - cellOffset a.1 a.2.1

theorem energy (x : Site l) (U : Configuration g l) :
    ∑ a : CellIndex g, cellComponent (site x a) a U ^ 2 = 2 * cloverEnergy x U := by
  rw [cloverEnergy,Fintype.sum_prod_type]
  unfold cornerAction
  rw [Finset.sum_comm (s := (Finset.univ : Finset AxisBits)),Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := cornerBase x d b
  simp only [cellComponent,site,sub_add_cancel,div_pow,← Finset.sum_div]
  rw [realMatrixEntry_sq,holonomyEnergy_sq,mul_pow,Real.sq_sqrt (by positivity)]
  have e : holonomyEnergy (framePlaquette y d U) = plaqEnergy y d U :=
    plaqEnergy_gauge y d (rootFrame U) U
  rw [e]
  field_simp
  ring

variable (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]

theorem centered (x : Site l) (h : (∫ U, cloverEnergy x U ∂μ) = sliceMean μ)
    (U : Configuration g l) :
    (∑ a, squareResidual μ (site x a) a U) = 2 * (cloverEnergy x U - sliceMean μ) := by
  have hi (a : CellIndex g) : Integrable (fun V => cellComponent (site x a) a V ^ 2) μ :=
    ((cellComponent_continuous _ _).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold squareResidual
  rw [Finset.sum_sub_distrib,← integral_finsetSum _ fun a _ => hi a]
  simp_rw [energy,integral_const_mul,h,mul_sub]

/-- Each pair uses a single configuration. No pairing of second moments. -/
def fourth (x y : Site l) :=
  (∑ a : CellIndex g, ∑ b : CellIndex g, ∫ U,
    squareResidual μ (site x a) a U * squareResidual μ (site y b) b U ∂μ) / 4

theorem combined (x y : Site l)
    (hx : (∫ U, cloverEnergy x U ∂μ) = sliceMean μ)
    (hy : (∫ U, cloverEnergy y U ∂μ) = sliceMean μ) :
    fourth μ x y = cloverPair μ x y := by
  have hc (z : Site l) (a : CellIndex g) : Continuous (squareResidual μ (site z a) a) :=
    ((cellComponent_continuous _ _).pow 2).sub continuous_const
  have hi (a b : CellIndex g) : Integrable (fun U =>
      squareResidual μ (site x a) a U * squareResidual μ (site y b) b U) μ :=
    ((hc x a).mul (hc y b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass : (∑ a : CellIndex g, ∑ b : CellIndex g, ∫ U,
      squareResidual μ (site x a) a U * squareResidual μ (site y b) b U ∂μ) =
      4 * cloverPair μ x y := by
    simp_rw [← integral_finsetSum _ fun b _ => hi _ b]
    rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b,
      cloverPair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,centered μ x hx,centered μ y hy]
    ring
  rw [fourth,mass,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]

open CloverNative
def nativeLaw (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  let W := ravelWilsonFamily g slope
  wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar

theorem native_mean (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (x : Site (ravelLattice g slope N p)) :
    (∫ U, cloverEnergy x U ∂nativeLaw g slope N p) = sliceMean (nativeLaw g slope N p) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  exact clover_mean W.haar (ravel_lattice_even (g := g) slope N p) (ravel_h_ge N p) x

instance native_probability (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    IsProbabilityMeasure (nativeLaw g slope N p) := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  change IsProbabilityMeasure (wilsonLaw g (ravelLattice g slope N p) (W.beta N p) W.haar)
  infer_instance

def moment (g : GaugeGroup) (slope c : ℝ) (N p i : ℕ) :=
  (c * CloverNative.scale g slope N p)^2 *
    fourth (nativeLaw g slope N p) 0 (tsite _ i)

theorem moment_read (g : GaugeGroup) (slope c : ℝ) (N p i : ℕ) :
    moment g slope c N p i = c^2 * CloverNative.read g slope N p i := by
  rw [moment,combined _ _ _ (native_mean _ _ _ _ _) (native_mean _ _ _ _ _),mul_pow,mul_assoc]
  rfl

/-- Retain the previous comparison statistic as a consequence of the direct evaluation. -/
def correction (g : GaugeGroup) (slope c : ℝ) (N p i : ℕ) (r : ℝ) :=
  zoomWeight r * moment g slope c N p i - target g

theorem native_balance (g : GaugeGroup) (slope c : ℝ) (N p i : ℕ) (r : ℝ) :
    correction g slope c N p i r =
      c^2 * (zoomWeight r * CloverNative.read g slope N p i) - target g := by
  rw [correction,moment_read,mul_left_comm]

variable {slope : ℝ} {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {H : ℝ → ℝ}

def residual (g : GaugeGroup) (slope c : ℝ) (m o : ℕ → ℕ) (a : ℕ × ℕ) (r : ℝ) :=
  correction g slope c (m a.2) (o a.1) (oddAddress (m a.2) r) r

theorem ordered_balance (L : Joint g slope m o F H) (c : ℝ)
    {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    Tendsto (fun a => residual g slope c m o a r) CloverSplit.nested
      (𝓝 (c^2 * (zoomWeight r * H r) - target g)) := by
  apply (((UV.fixed L rp (fit.trans_lt radius_lt)).const_mul (zoomWeight r)).const_mul
    (c^2) |>.sub_const (target g)).congr
  intro a
  exact (native_balance g slope c _ _ _ _).symm


/-- The native envelope has supremum one. Use one amplitude for all
meshes, volumes, displacements and radii on this comparison. -/
def amplitude (g : GaugeGroup) := Real.sqrt (target g)

theorem calibrated_error (hg : g.IsSimple) (slope : ℝ) (m o : ℕ → ℕ)
    (a : ℕ × ℕ) (r : ℝ) :
    residual g slope (amplitude g) m o a r =
      target g * (zoomWeight r * UV.sample g slope m o a r - 1) := by
  have ht : 0 < target g := Wick.amplitude_positive hg
  rw [residual,native_balance,amplitude,Real.sq_sqrt ht.le,mul_sub,mul_one]
  rfl

def resolved (N : ℕ) := {r : ℝ | 0 < r ∧ r ≤ traceRadius ∧ 1 ≤ oddScale r N}

theorem sharp_balance (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (o : ℕ → ℕ) :
    ∀ᶠ a in CloverSplit.nested, IsLUB
      (residual g slope (amplitude g) m o a '' resolved (m a.2)) 0 := by
  have ht : 0 < target g := Wick.amplitude_positive hg
  filter_upwards [(hm.tendsto_atTop.comp CloverSplit.nested_mesh).eventually
    (scale_exact hg hs)] with a sat
  obtain ⟨cap,hit⟩ := sat (o a.1)
  constructor
  · rintro _ ⟨r,⟨rp,fit,ok⟩,rfl⟩
    rw [calibrated_error hg]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr (cap r rp fit ok))
  · intro b upper
    by_contra! neg
    have less : b / target g + 1 < 1 := by
      exact add_lt_of_neg_of_le (div_neg_of_neg_of_pos neg ht) le_rfl
    obtain ⟨r,rp,fit,ok,hr⟩ := hit _ less
    have ub := upper (show residual g slope (amplitude g) m o a r ∈
      residual g slope (amplitude g) m o a '' resolved (m a.2) from ⟨r,⟨rp,fit,ok⟩,rfl⟩)
    rw [calibrated_error hg,mul_comm] at ub
    exact (not_lt_of_ge ((le_div_iff₀ ht).mpr ub)) (lt_sub_iff_add_lt.mpr hr)

/-- A fixed physical zero of the ordered correction, or near cancellation
arbitrarily far down the grid. Keep the original mesh and volume order. -/
theorem persistent_or_moving (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F H) {ρ : Measure ℝ} (rep : CloverSplit.Represents H ρ) :
    (∃ r ∈ Set.Ioc (0:ℝ) traceRadius, Tendsto
      (fun a => residual g slope (amplitude g) m o a r) CloverSplit.nested (𝓝 0)) ∨
    (∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ a in CloverSplit.nested,
      ∃ r ∈ resolved (m a.2), r < δ ∧
        |residual g slope (amplitude g) m o a r| < ε) := by
  have ht : 0 < target g := Wick.amplitude_positive hg
  by_cases h : UV.escaping g slope m o
  · right
    intro δ ε dp ep
    obtain ⟨_,_,up⟩ := h δ dp
    have less : -ε / target g + 1 < 1 :=
      add_lt_of_neg_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos ep) ht) le_rfl
    filter_upwards [up _ less,sharp_balance hg hs L.meshMono o] with a hit sat
    obtain ⟨r,⟨rp,fit⟩,small,ok,hi⟩ := hit.1
    have mem : r ∈ resolved (m a.2) := ⟨rp,fit,ok⟩
    refine ⟨r,mem,small,abs_lt.mpr ⟨?_,lt_of_le_of_lt (sat.1 ⟨r,mem,rfl⟩) ep⟩⟩
    rw [calibrated_error hg,mul_comm]
    exact (div_lt_iff₀ ht).mp (lt_sub_iff_add_lt.mpr hi)
  · left
    rw [UV.ceiling_escape hg hs L rep] at h
    push Not at h
    obtain ⟨r,mem,ge⟩ := h
    have eq := le_antisymm (limit_cap L mem.1 mem.2 hg hs) ge
    have lim := ordered_balance L (amplitude g) mem.1 mem.2
    rw [amplitude,Real.sq_sqrt ht.le,eq,mul_one,sub_self] at lim
    exact ⟨r,mem,lim⟩


open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic SadicGeomContext
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T) (len : σ.LengthVec β ℓ) (ex : 1 < β) (tr : σ.IsTrapSet β ℓ T)

def measured (μ : Measure (Configuration g l)) (x : Site l) (U : Configuration g l) :=
  (∑ a : CellIndex g, squareResidual μ (site x a) a U) / 2

theorem measured_eq (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    measured (nativeLaw g slope N p) x U =
      cloverEnergy x U - sliceMean (nativeLaw g slope N p) := by
  rw [measured,centered _ _ (native_mean _ _ _ _ _),mul_div_cancel_left₀ _ two_ne_zero]

def pulse (v : Thread) (k : ℕ) (t u : ℤ) (g : GaugeGroup) (slope c : ℝ)
    (N p i : ℕ) :=
  let μ := nativeLaw g slope N p
  let z := c * CloverNative.scale g slope N p
  ∫ U, twoTime R len ex tr v k t u
    (orientation R v t k * (z * measured μ 0 U))
    (orientation R v u k * (z * measured μ (tsite _ i) U)) ∂μ

theorem actual_pulse (v : Thread) (k : ℕ) (t u : ℤ) (g : GaugeGroup) (slope c : ℝ)
    (N p i : ℕ) :
    pulse R len ex tr v k t u g slope c N p i =
      (c^2 * CloverNative.read g slope N p i) * overlapFactor R len ex tr v k t u := by
  let μ := nativeLaw g slope N p
  have h : CloverNative.read g slope N p i =
      CloverNative.scale g slope N p ^ 2 * cloverPair μ 0 (tsite _ i) := rfl
  rw [h,pulse,cloverPair,← integral_const_mul,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with U
  simp only [twoTime_read,overlapFactor,μ,measured_eq]
  ring

variable {d : ℕ} [NeZero d] {D : Family d} (seq : ℕ → D.ι) (hd : 2 ≤ d) (j : Fin d)
local notation "X" => ShiftSpace D seq
local notation "C" => canonicalCtx D

def sharedFactor (a b : ℕ → ℤ) (obs : ℕ → X → Thread) (w : X) (r : ℝ) :=
  let k := depthAt R r
  overlapMean seq hd j R len ex tr k (a k) w (obs k) (b k)

def sharedPulse (a b : ℕ → ℤ) (obs : ℕ → X → Thread) (w : X)
    (g : GaugeGroup) (slope c : ℝ) (N p : ℕ) (r : ℝ) :=
  let k := depthAt R r
  ⨍ y in decoded seq hd j (record seq w k),
    pulse R len ex tr (obs k ((C).decode seq hd j rfl y)) k (a k) (b k)
      g slope c N p (oddAddress N r) ∂(C).haar

theorem shared_eq (a b : ℕ → ℤ) (obs : ℕ → X → Thread) (w : X)
    (g : GaugeGroup) (slope c : ℝ) (N p : ℕ) (r : ℝ) :
    sharedPulse R len ex tr seq hd j a b obs w g slope c N p r =
      (c^2 * atTime g slope N p r) * sharedFactor R len ex tr seq hd j a b obs w r := by
  unfold sharedPulse sharedFactor overlapMean atTime
  dsimp only
  simp_rw [actual_pulse]
  rw [setAverage_eq,setAverage_eq,integral_const_mul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem shared_limit (L : Joint g slope m o F H) (a b : ℕ → ℤ) (obs : ℕ → X → Thread)
    (w : X) (c : ℝ) {r : ℝ} (rp : 0 < r) (fit : r ≤ traceRadius) :
    Tendsto (fun z : ℕ × ℕ => zoomWeight r *
      sharedPulse R len ex tr seq hd j a b obs w g slope c (m z.2) (o z.1) r)
      CloverSplit.nested
      (𝓝 (zoomWeight r * (c^2 * H r) * sharedFactor R len ex tr seq hd j a b obs w r)) := by
  apply ((((UV.fixed L rp (fit.trans_lt radius_lt)).const_mul (c^2)).const_mul
    (zoomWeight r)).mul_const _).congr
  intro z
  rw [shared_eq,mul_assoc]
  rfl

theorem gap_preserves_correction (a b : ℕ → ℤ) (obs : ℕ → X → Thread)
    (hc : ∀ k, Continuous (obs k)) :
    ∀ᵐ y ∂(C).haar, ∀ B : ℝ → ℝ,
      Tendsto (fun r => B r * sharedFactor R len ex tr seq hd j a b obs
        ((C).decode seq hd j rfl y) r) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto B (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [overlap_average seq hd j R len ex tr a b obs hc] with y gram
  intro B
  let f := sharedFactor R len ex tr seq hd j a b obs ((C).decode seq hd j rfl y)
  have lim : Tendsto f (𝓝[>] 0) (𝓝 1) := gram.comp (depth_limit R len ex tr)
  constructor
  · intro h
    have q := h.div lim one_ne_zero
    rw [zero_div] at q
    apply q.congr'
    filter_upwards [lim.eventually_ne one_ne_zero] with r hr
    exact mul_div_cancel_right₀ (B r) hr
  · intro h
    simpa only [zero_mul] using h.mul lim


open CloverNative.Assembly
open UV.Recut (radius radius_positive radius_small)

variable {hm : StrictMono m} {S : Row g slope m o hm F}
    {A : History.Family g slope} {W : Recut.Tables}
    {row base : ℕ → History.Law} {rows : Bands.Rows}
    (P : Record A W S row base rows)

/-- Fourth moment of the original finite plaquettes at two positive half-times.
The limit uses the row's mesh followed by its volume order. -/
def atProbe (g : GaugeGroup) (slope c : ℝ) (m o : ℕ → ℕ)
    (a : ℕ × ℕ) (i h : ℕ) :=
  moment g slope c (m a.2) (o a.1)
    (oddAddress (m a.2) (probes i).val + oddAddress (m a.2) (probes h).val + 2)

def recorded (ν : History.Law) (i h : ℕ) :=
  ∫ x, History.readout ν (2*i+1) x * History.readout ν (2*h+1) x ∂(ν : Measure History.Cube)

theorem recorded_eq (i h : ℕ) : recorded P.law i h =
    S.timeRead ((probes i).val + (probes h).val) := by
  rw [recorded,← History.decode_eq,P.gram]

theorem record_fourth (hs : 0 < slope) (c : ℝ) (i h : ℕ) :
    Tendsto (fun a => atProbe g slope c m o a i h) CloverSplit.nested
      (𝓝 (c^2 * recorded P.law i h)) := by
  rw [recorded_eq P]
  apply ((cross_limit hs S.pair.axial (probes i) (probes h)).const_mul (c^2)).congr
  intro a
  exact (moment_read g slope c _ _ _).symm

theorem split_fourth (i h : ℕ) :
    recorded P.law i h =
      (∫ x, History.ratio P.law (2*i+1) x * History.ratio P.law (2*h+1) x
        ∂(P.physical : Measure History.Cube)) + History.boundary P.law (2*i+1) (2*h+1) := by
  rw [recorded_eq P,P.split]

theorem live_slot (i : ℕ) : 0 < History.slack P.law (2*i+1) := by
  apply P.built.singles (2*i)
  rw [Assembly.even]

theorem sample_mass (i : ℕ) :
    recorded P.law i i =
      History.entry P.law (2*i+1) (2*i+1) / History.slack P.law (2*i+1) := by
  rw [recorded,← History.decode_eq,History.decode,← sq,Real.sq_sqrt (live_slot P i).le]

theorem sample_time (i : ℕ) : recorded P.law i i = S.timeRead (radius i) := by
  rw [recorded_eq P,probes,add_halves]

theorem sample_budget (i : ℕ) :
    History.slack P.law (2*i+1) * (1 + recorded P.law i i) = History.budget (2*i+1) := by
  rw [sample_mass P,mul_add,mul_one,mul_div_cancel₀ _ (live_slot P i).ne',
    History.slack,sub_add_cancel]


/-- Both pulses read the history being integrated. The thread may depend
on the whole history, with a different measurable readout at each depth. -/
def recordPulse (ν : History.Law) (obs : ℕ → History.Cube → Thread)
    (a b : ℕ → ℤ) (i : ℕ) :=
  ∫ x, let v := obs i x
       let z := History.readout ν (2*i+1) x
       twoTime R len ex tr v i (a i) (b i)
         (orientation R v (a i) i * z) (orientation R v (b i) i * z)
    ∂(ν : Measure History.Cube)

theorem same_sample (ν : History.Law) (obs : ℕ → History.Cube → Thread)
    (a b : ℕ → ℤ) (i : ℕ) :
    recordPulse R len ex tr ν obs a b i =
      ∫ x, overlapFactor R len ex tr (obs i x) i (a i) (b i) *
        (History.readout ν (2*i+1) x * History.readout ν (2*i+1) x)
        ∂(ν : Measure History.Cube) := by
  unfold recordPulse
  apply integral_congr_ae
  filter_upwards with x
  simp only [twoTime_read,overlapFactor]
  ring

theorem read_sandwich (ν : History.Law) (obs : ℕ → History.Cube → Thread)
    (meas : ∀ i, Measurable (obs i)) (a b : ℕ → ℤ) (i : ℕ) :
    ∃ v w : Thread,
      overlapFactor R len ex tr v i (a i) (b i) * recorded ν i i ≤
        recordPulse R len ex tr ν obs a b i ∧
      recordPulse R len ex tr ν obs a b i ≤
        overlapFactor R len ex tr w i (a i) (b i) * recorded ν i i := by
  let f := fun v => overlapFactor R len ex tr v i (a i) (b i)
  have cf : Continuous f := factor_cont R len ex tr i (a i) (b i)
  obtain ⟨v,_,lo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cf.continuousOn
  obtain ⟨w,_,hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.continuousOn
  obtain ⟨u,_,cap⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.norm.continuousOn
  let z := History.readout ν (2*i+1)
  have cz := History.readout_cont ν (2*i+1)
  have hz : Integrable (fun x => z x * z x) (ν : Measure History.Cube) :=
    (cz.mul cz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have prod : Integrable (fun x => f (obs i x) * (z x * z x)) (ν : Measure History.Cube) :=
    hz.bdd_mul (c := ‖f u‖) (cf.measurable.comp (meas i)).aestronglyMeasurable
      (Eventually.of_forall fun x => cap (Set.mem_univ (obs i x)))
  refine ⟨v,w,?_⟩
  rw [same_sample,recorded,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hz.const_mul (f v)) prod
    (fun x => mul_le_mul_of_nonneg_right (lo (Set.mem_univ (obs i x))) (mul_self_nonneg _)),
    integral_mono prod (hz.const_mul (f w))
    (fun x => mul_le_mul_of_nonneg_right (hi (Set.mem_univ (obs i x))) (mul_self_nonneg _))⟩

theorem shared_record_limit (hg : g.IsSimple) (hs : 0 < slope)
    (obs : ℕ → History.Cube → Thread) (meas : ∀ i, Measurable (obs i)) (a b : ℕ → ℤ) :
    Tendsto (fun i => zoomWeight (radius i) *
      (recordPulse R len ex tr P.law obs a b i - recorded P.law i i)) atTop (𝓝 0) := by
  choose v w bounds using read_sandwich R len ex tr P.law obs meas a b
  let z (i : ℕ) := zoomWeight (radius i) * recorded P.law i i
  have unit : ∀ᶠ i in atTop, 0 ≤ z i ∧ z i ≤ 1 := by
    filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i fit
    have pos := radius_positive i
    unfold z
    rw [sample_time P]
    exact ⟨mul_nonneg (zoomWeight_pos pos (fit.trans radius_lt)).le
      (limit_order S.pair.axial hs pos le_rfl).1,limit_cap S.pair.axial pos fit.le hg hs⟩
  have side (p : ℕ → Thread) : Tendsto (fun i =>
      (overlapFactor R len ex tr (p i) i (a i) (b i) - 1) * z i) atTop (𝓝 0) := by
    have lim : Tendsto (fun i => overlapFactor R len ex tr (p i) i (a i) (b i) - 1)
        atTop (𝓝 0) := by
      simpa only [sub_self,overlapFactor] using (moving_limit R len ex tr p a b).sub_const 1
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp lim)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [unit] with i ui
    rw [norm_mul,Real.norm_of_nonneg ui.1]
    exact mul_le_of_le_one_right (norm_nonneg _) ui.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (side v) (side w)
  · intro i
    have h := mul_le_mul_of_nonneg_left (sub_le_sub (bounds i).1 (le_refl (recorded P.law i i))) (show 0 ≤ zoomWeight (radius i) from mul_nonneg (pow_pos (radius_positive i) 8).le (sq_nonneg _))
    unfold z
    exact le_trans (le_of_eq (by ring)) h
  · intro i
    have h := mul_le_mul_of_nonneg_left (sub_le_sub (bounds i).2 (le_refl (recorded P.law i i))) (show 0 ≤ zoomWeight (radius i) from mul_nonneg (pow_pos (radius_positive i) 8).le (sq_nonneg _))
    unfold z
    exact le_trans h (le_of_eq (by ring))


def diagonal (ν : History.Law) (i : ℕ) :=
  zoomWeight (radius i) *
    (History.entry ν (2*i+1) (2*i+1) / History.slack ν (2*i+1))

theorem exact_diagonal (i : ℕ) :
    diagonal P.law i = zoomWeight (radius i) * S.timeRead (radius i) := by
  rw [diagonal,← sample_mass P,sample_time P]

theorem diagonal_law (hg : g.IsSimple) (hs : 0 < slope) (B : ℝ) :
    Tendsto (diagonal P.law) atTop (𝓝 B) ↔ UVRead S.timeRead B := by
  rw [UV.Recut.all_times hg hs S.pair.axial]
  exact iff_of_eq (congrArg (fun f : ℕ → ℝ => Tendsto f atTop (𝓝 B))
    (funext (exact_diagonal P)))

theorem direct_coefficient (hg : g.IsSimple) (hs : 0 < slope)
    (obs : ℕ → History.Cube → Thread) (meas : ∀ i, Measurable (obs i))
    (a b : ℕ → ℤ) (B : ℝ) :
    Tendsto (fun i => zoomWeight (radius i) * recordPulse R len ex tr P.law obs a b i)
      atTop (𝓝 B) ↔ UVRead S.timeRead B := by
  rw [← diagonal_law P hg hs]
  have diff := shared_record_limit R len ex tr P hg hs obs meas a b
  constructor
  · intro h
    have z := h.sub diff
    rw [sub_zero] at z
    apply z.congr
    intro i
    rw [diagonal,← sample_mass P,mul_sub,sub_sub_cancel]
  · intro h
    have z := diff.add h
    rw [zero_add] at z
    apply z.congr
    intro i
    rw [diagonal,← sample_mass P,mul_sub,sub_add_cancel]

theorem physical_coefficient (hg : g.IsSimple) (hs : 0 < slope)
    (obs : ℕ → History.Cube → Thread) (meas : ∀ i, Measurable (obs i)) (a b : ℕ → ℤ) :
    (∃ B : ℝ, 0 < B ∧ Tendsto
      (fun i => zoomWeight (radius i) * recordPulse R len ex tr P.law obs a b i)
      atTop (𝓝 B)) ↔
      (∃! ν, UV.LimitMeasure S.timeRead ν) ∧ ¬ UV.LimitMeasure S.timeRead 0 := by
  simp_rw [direct_coefficient R len ex tr P hg hs obs meas a b]
  exact UV.positive_iff hg hs S.pair.axial S.pair.spectral


/-- Compute the normalization from a positive limit of the measured
fourth moment. Its square is forced by the real Lie rank. -/
theorem record_calibration (hg : g.IsSimple) (hs : 0 < slope)
    {B : ℝ} (bp : 0 < B) (law : Tendsto (diagonal P.law) atTop (𝓝 B)) (c : ℝ) :
    S.Calibrated c ↔ c = Real.sqrt (target g / B) := by
  have q := (diagonal_law P hg hs B).mp law
  have limit : UVRead (fun t => c^2 * S.timeRead t) (c^2 * B) := by
    unfold UVRead at q ⊢
    exact (q.const_mul (c^2)).congr fun t => mul_left_comm _ _ _
  have tpos : 0 < target g := Wick.amplitude_positive hg
  constructor
  · rintro ⟨cp,cal⟩
    have eq : c^2 * B = target g := tendsto_nhds_unique limit cal
    rw [← eq,mul_div_cancel_right₀ _ bp.ne',Real.sqrt_sq cp.le]
  · intro eq
    have cp : 0 < c := eq.symm ▸ Real.sqrt_pos.mpr (div_pos tpos bp)
    have scaleEq : c^2 * B = target g := by
      rw [eq,Real.sq_sqrt (div_pos tpos bp).le,div_mul_cancel₀ _ bp.ne']
    exact ⟨cp,scaleEq ▸ limit⟩

theorem funded_fourth (hg : g.IsSimple) (hs : 0 < slope) (fund : Funded P.law) :
    ∃ B : ℝ, 0 < B ∧ Tendsto (diagonal P.law) atTop (𝓝 B) ∧
      S.Calibrated (Real.sqrt (target g / B)) ∧
      ∀ (obs : ℕ → History.Cube → Thread), (∀ i, Measurable (obs i)) →
      ∀ a b : ℕ → ℤ, Tendsto (fun i => zoomWeight (radius i) *
        ((Real.sqrt (target g / B))^2 * recordPulse R len ex tr P.law obs a b i))
        atTop (𝓝 (3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4)) := by
  obtain ⟨i,fit,K,fin⟩ := original_bound P fund
  obtain ⟨B,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
  have bp := lo.trans_le hi
  have diag := (diagonal_law P hg hs B).mpr law
  refine ⟨B,bp,diag,(record_calibration P hg hs bp diag _).mpr rfl,?_⟩
  intro obs meas a b
  have lim := ((direct_coefficient R len ex tr P hg hs obs meas a b B).mpr law).const_mul
    ((Real.sqrt (target g / B))^2)
  have tp : 0 < target g := Wick.amplitude_positive hg
  have eq : (Real.sqrt (target g / B))^2 * B = target g := by
    rw [Real.sq_sqrt (div_pos tp bp).le,div_mul_cancel₀ _ bp.ne']
  rw [eq] at lim
  exact lim.congr fun _ => mul_left_comm _ _ _

/-- The remaining word and spacetime inputs stay on the selected record. -/
theorem finish_record (hg : g.IsSimple) (hs : 0 < slope) (fund : Funded P.law)
    (words : S.Wilson)
    (build : ∀ B : ℝ, 0 < B → Tendsto (diagonal P.law) atTop (𝓝 B) →
      P.Realization (Real.sqrt (target g / B))) :
    ∃ T : Hierarchy (model g slope m hm), T.Properties o := by
  obtain ⟨i,fit,K,fin⟩ := original_bound P fund
  obtain ⟨B,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
  have bp := lo.trans_le hi
  have diag := (diagonal_law P hg hs B).mpr law
  exact S.finish hg words ((record_calibration P hg hs bp diag _).mpr rfl)
    (P.realize (build B bp diag))


/-- At every positive time in the sampling range, evaluate the full
fourth moment on the temporal section of this very record. -/
theorem sector_fourth (Q : Sector P) (c : ℝ) {r : ℝ} (rp : 0 < r) (fit : r < 1) :
    Tendsto (fun a : ℕ × ℕ =>
      moment g slope c (m a.2) (o a.1) (oddAddress (m a.2) r)) CloverSplit.nested
      (𝓝 (c^2 * ‖Q.U (traceState Q.cut (half_pos rp))‖^2)) := by
  have gram := Q.gram (r/2) (r/2) (half_pos rp) (half_pos rp)
  rw [inner_self_eq_norm_sq_to_K,add_halves] at gram
  have eq : ‖Q.U (traceState Q.cut (half_pos rp))‖^2 = S.timeRead r := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact gram
  rw [eq]
  apply ((UV.fixed S.pair.axial rp fit).const_mul (c^2)).congr
  intro a
  exact (moment_read g slope c _ _ _).symm

/-- Conditional handoff to the public hierarchy. The selection and
temporal sector come from full_selection. Higher words, funding and
the spacetime realization are explicit obligations on its record. -/
theorem joint_of_direct_data
    (data : ∀ G : GaugeGroup, G.IsSimple → ∃ s : ℝ, 0 < s ∧
      ∃ A : History.Family G s, ∃ W : Recut.Tables,
        ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
          {S : Row G s m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
          (P : Record A W S row base rows), Nonempty (Sector P) →
          S.Wilson ∧ Funded P.law ∧
            ∀ B : ℝ, 0 < B → Tendsto (diagonal P.law) atTop (𝓝 B) →
              P.Realization (Real.sqrt (target G / B))) : JointExistence := by
  intro G hg
  obtain ⟨s,hs,A,W,source⟩ := data G hg
  obtain ⟨m,hm,F,row,base,rows,reg,_,_,select⟩ := full_selection hg hs A W
  refine ⟨model G s m hm,reg,?_⟩
  intro p hp
  obtain ⟨q,hq,S,P,sectorData,_⟩ := select p hp
  obtain ⟨words,fund,build⟩ := source P sectorData
  exact ⟨q,hq,finish_record P hg hs fund words build⟩

end Wilson
end
end NativePisotInterface.Singular.Past
#print axioms NativePisotInterface.Singular.Past.Wilson.combined
#print axioms NativePisotInterface.Singular.Past.Wilson.native_balance
#print axioms NativePisotInterface.Singular.Past.Wilson.ordered_balance
#print axioms NativePisotInterface.Singular.Past.Wilson.sharp_balance
#print axioms NativePisotInterface.Singular.Past.Wilson.persistent_or_moving
#print axioms NativePisotInterface.Singular.Past.Wilson.actual_pulse
#print axioms NativePisotInterface.Singular.Past.Wilson.shared_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.gap_preserves_correction
#print axioms NativePisotInterface.Singular.Past.Wilson.record_fourth
#print axioms NativePisotInterface.Singular.Past.Wilson.split_fourth
#print axioms NativePisotInterface.Singular.Past.Wilson.sample_mass
#print axioms NativePisotInterface.Singular.Past.Wilson.shared_record_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.direct_coefficient
#print axioms NativePisotInterface.Singular.Past.Wilson.physical_coefficient
#print axioms NativePisotInterface.Singular.Past.Wilson.record_calibration
#print axioms NativePisotInterface.Singular.Past.Wilson.funded_fourth
#print axioms NativePisotInterface.Singular.Past.Wilson.finish_record
#print axioms NativePisotInterface.Singular.Past.Wilson.sector_fourth
#print axioms NativePisotInterface.Singular.Past.Wilson.joint_of_direct_data
