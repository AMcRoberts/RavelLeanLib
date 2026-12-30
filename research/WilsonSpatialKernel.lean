import research.WilsonMomentum

/-! Recover the separated Wilson two-point kernel from the joint law.
The energy trace vectors and the spatial translations use one spectral
embedding, including the atom removed by the connected construction. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular
open Foundations.Logic.Survival WilsonSlots
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson Repoint CrossTime SpaceTime LocalHull
open MeasureTheory Filter Topology _root_.YangMills
open Foundations.Substitutions.YangMills.Spectral (translation move move_ae wave)
open scoped Classical InnerProductSpace ENNReal
noncomputable section

section Transfer
variable {ρ : Measure ℝ} {μ : Measure Spacetime}

private theorem orbit_dense (live : Integrable UV.inverseMass ρ) :
    DenseRange (Finsupp.linearCombination ℂ (fun t => RealTime.act t (UV.source live))) := by
  apply Source.dense_of_total (H := { carrier := TraceSpace ρ })
  exact Source.detects live

private def undamp (x : TraceSpace ρ) (e : ℝ) := (((1+|e|)^4:ℝ):ℂ) * x e

private theorem undamp_pair (x y : TraceSpace ρ) :
    Integrable (fun e => ⟪undamp x e,undamp y e⟫_ℂ) (Source.damped ρ) ∧
    (∫ e, ⟪undamp x e,undamp y e⟫_ℂ ∂Source.damped ρ) = ⟪x,y⟫_ℂ := by
  let w := fun e => ENNReal.ofReal (UV.inverseMass e)
  have mw : Measurable w := by unfold w UV.inverseMass; fun_prop
  have fin : ∀ᵐ e ∂ρ, w e < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (e : ℝ) : (w e).toReal • ⟪undamp x e,undamp y e⟫_ℂ = ⟪x e,y e⟫_ℂ := by
    have square : ⟪undamp x e,undamp y e⟫_ℂ = ((1+|e|)^8:ℝ) • ⟪x e,y e⟫_ℂ := by
      simp only [undamp,Complex.real_smul,RCLike.inner_apply,map_mul,map_pow,
        Complex.conj_ofReal,Complex.ofReal_pow]
      ring
    unfold w UV.inverseMass
    rw [square,ENNReal.toReal_ofReal (by positivity),smul_smul,inv_mul_cancel₀ (by positivity),
      one_smul]
  rw [Source.damped,integrable_withDensity_iff_integrable_smul' mw fin,
    integral_withDensity_eq_integral_toReal_smul mw fin,L2.inner_def]
  exact ⟨(L2.integrable_inner (𝕜 := ℂ) x y).congr (Eventually.of_forall fun e => (eq e).symm),
    integral_congr_ae (Eventually.of_forall eq)⟩

/-- Keep both summands of the measured energy law. Their direct sum
preserves the full Gram form, so either coordinate is continuous. -/
private theorem split_coordinates {ν : Measure ℝ} (split : μ.map time + ν = Source.damped ρ) :
    ∃ L : TraceSpace ρ → Lp ℂ 2 μ, Continuous L ∧
      ∀ x, ∀ᵐ p ∂μ, L x p = undamp x (time p) := by
  have mem (x : TraceSpace ρ) : MemLp (undamp x) 2 (μ.map time + ν) := by
    rw [split]
    have c : Continuous (fun e : ℝ => (((1+|e|)^4:ℝ):ℂ)) := by fun_prop
    have meas : StronglyMeasurable (undamp x) := c.stronglyMeasurable.mul (Lp.stronglyMeasurable x)
    refine (memLp_two_iff_integrable_sq_norm meas.aestronglyMeasurable).mpr ?_
    exact (undamp_pair x x).1.re.congr (Eventually.of_forall fun e =>
      inner_self_eq_norm_sq (𝕜 := ℂ) (undamp x e))
  let left := fun x => (mem x).left_of_add_measure.comp_of_map Energy.time_measurable.aemeasurable
  let right := fun x => (mem x).right_of_add_measure
  let L := fun x => (left x).toLp _
  let R := fun x => (right x).toLp _
  let U := fun x => WithLp.toLp 2 (L x,R x)
  have l (x) : ∀ᵐ p ∂μ, L x p = undamp x (time p) := (left x).coeFn_toLp
  have r (x) : ∀ᵐ e ∂ν, R x e = undamp x e := (right x).coeFn_toLp
  have gram (x y : TraceSpace ρ) : ⟪U x,U y⟫_ℂ = ⟪x,y⟫_ℂ := by
    obtain ⟨int,val⟩ := undamp_pair x y
    rw [← split] at int val
    obtain ⟨a,b⟩ := integrable_add_measure.mp int
    rw [integral_add_measure a b,integral_map Energy.time_measurable.aemeasurable a.1] at val
    refine Eq.trans ?_ val
    rw [WithLp.prod_inner_apply]
    change ⟪L x,L y⟫_ℂ + ⟪R x,R y⟫_ℂ = _
    rw [L2.inner_def,L2.inner_def]
    apply congrArg₂ (· + ·)
    · apply integral_congr_ae
      filter_upwards [l x,l y] with p h k
      rw [h,k]
    apply integral_congr_ae
    filter_upwards [r x,r y] with e h k
    rw [h,k]
  have cont : Continuous U := by
    apply Words.continuous_gram (H := { carrier := WithLp 2 (Lp ℂ 2 μ × TraceSpace ν) })
    simp only [gram]
    exact continuous_fst.inner continuous_snd
  exact ⟨L,(WithLp.continuous_fst 2 _ _).comp cont,l⟩

private theorem identify_coordinates {ν : Measure ℝ} (J : TraceSpace ρ →L[ℂ] Lp ℂ 2 μ)
    (split : μ.map time + ν = Source.damped ρ)
    (q : Measure.QuasiMeasurePreserving time μ ρ)
    (u : ℝ → TraceSpace ρ) (dense : DenseRange (Finsupp.linearCombination ℂ u))
    (eq : ∀ t, ∀ᵐ p ∂μ, J (u t) p = undamp (u t) (time p)) (x : TraceSpace ρ) :
    ∀ᵐ p ∂μ, J x p = undamp x (time p) := by
  let w := fun p : Spacetime => (((1+|time p|)^4:ℝ):ℂ)
  unfold undamp at eq
  have sums (c : ℝ →₀ ℂ) (s : Finset ℝ) :
      ∀ᵐ p ∂μ, J (∑ i ∈ s, c i • u i) p = w p * (∑ i ∈ s, c i • u i) (time p) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty,map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 μ,q.ae (Lp.coeFn_zero ℂ 2 ρ)] with p h k
      rw [h,k,Pi.zero_apply,Pi.zero_apply,mul_zero]
    | @insert i s hi ih =>
      let v := ∑ j ∈ s, c j • u j
      rw [Finset.sum_insert hi,map_add,map_smul]
      filter_upwards [Lp.coeFn_add (c i • J (u i)) (J v),q.ae (Lp.coeFn_add (c i • u i) v),
        Lp.coeFn_smul (c i) (J (u i)),q.ae (Lp.coeFn_smul (c i) (u i)),eq i,ih]
        with p a b d e f g
      change J v p = w p * v (time p) at g
      change (c i • J (u i) + J v) p = w p * (c i • u i + v) (time p)
      rw [a,b,Pi.add_apply,Pi.add_apply,d,e,Pi.smul_apply,Pi.smul_apply,f,g,
        smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm (w p) (c i)]
  obtain ⟨L,cont,read⟩ := split_coordinates split
  have same : J x = L x := by
    refine dense.induction_on (p := fun y => J y = L y) x (isClosed_eq J.continuous cont) ?_
    intro c
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Lp.ext
    filter_upwards [sums c c.support,read (∑ i ∈ c.support, c i • u i)] with p a b
    exact a.trans b.symm
  rw [same]
  exact read x

private theorem clock_wave (t : ℝ) (p : Spacetime) :
    wave (event 0 t) p = RealTime.phase t (time p) := by
  rw [wave,event_time,Energy.axisTime,EuclideanSpace.inner_single_right,RealTime.phase]
  congr 1
  simp [time,mul_comm,mul_assoc]

private theorem pull_value {H : HilbertSpace} (T : TranslationAction H) (x y : H.carrier)
    (f : Frequency.S.Model (Frequency.law T x)) (eq : Frequency.embed T x f = y) :
    Frequency.pull T x y = f := by
  apply ext_inner_right ℂ
  intro z
  rw [Frequency.pull_inner,← eq,LinearIsometry.inner_map_map]

private theorem embedded_pair {H : HilbertSpace} (T : TranslationAction H) (x : H.carrier)
    (f k : Frequency.S.Model (Frequency.law T x)) :
    ⟪Frequency.embed T x f, Frequency.embed T x k⟫_ℂ = ⟪f,k⟫_ℂ :=
  (Frequency.embed T x).inner_map_map f k

end Transfer

variable {g : GaugeGroup} {s : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} {S : Row g s m o hm F} {A : History.Family g s}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
    {K : Record (allWords (grid g s) A) W S row base rows}
    (B : Action (grid g s) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < s)

local notation "R" => SpaceTime.translations (native B Q)
local notation "X" => TraceSpace S.spectrum
local notation "seed" => Source.seed (S := S) hg hs
local notation "src" => Tangent.kept B Q 0 seed
local notation "μ₀" => projectedLaw B Q hg hs

private theorem clock_split :
    (μ₀).map time + Source.unresolved B Q hg hs = Source.damped S.spectrum := by
  rw [projectedLaw,Source.marginal_axis B Q hs,← Source.original B hg hs]
  exact Source.project_split B Q hs (Source.origin B hg hs)

theorem projected_clock : Measure.QuasiMeasurePreserving time μ₀ S.spectrum := by
  refine ⟨Energy.time_measurable,?_⟩
  have le : (μ₀).map time ≤ Source.damped S.spectrum := by
    rw [← clock_split B Q hg hs]
    exact Measure.le_add_right le_rfl
  exact le.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)

def traceEmbedding : Frequency.S.Model μ₀ →ₗᵢ[ℂ] sector (native B Q) :=
  Frequency.embed R src

def traceCoordinates : X →L[ℂ] Frequency.S.Model μ₀ :=
  (Frequency.pull R src).comp (Tangent.kept B Q 0)

private theorem seed_shift (t : ℝ) :
    (R).operator (event 0 t) src = Tangent.kept B Q 0 (RealTime.act t seed) := by
  apply ext_inner_left ℂ
  intro y
  refine (Source.restricted_pair (native B Q) y (includeAt B 0 seed) 0 t).trans ?_
  change ⟪y.val,Q.op 0 t (includeAt B 0 seed)⟫_ℂ = _
  rw [Q.placed,zero_add]
  have h := Source.orth (native B Q) (includeAt B 0 (RealTime.act t seed)) y
  rw [Source.remainder,inner_sub_right] at h
  exact sub_eq_zero.mp h

private theorem embed_seed (t : ℝ) :
    Frequency.embed R src
      (translation (Frequency.law R src) (event 0 t) (Frequency.S.base (Frequency.law R src))) =
      Tangent.kept B Q 0 (RealTime.act t seed) :=
  (Frequency.embed_char R src (event 0 t)).trans (seed_shift B Q hg hs t)

private theorem coordinates_seed (t : ℝ) :
    traceCoordinates B Q hg hs (RealTime.act t seed) =
      translation (Frequency.law R src) (event 0 t) (Frequency.S.base (Frequency.law R src)) :=
  pull_value R src _ _ (embed_seed B Q hg hs t)

theorem trace_coordinates (x : X) :
    ∀ᵐ p ∂μ₀, traceCoordinates B Q hg hs x p = (((1+|time p|)^4:ℝ):ℂ) * x (time p) := by
  let live := UV.critical_energy hg hs S.pair.axial S.pair.spectral
  have q := projected_clock B Q hg hs
  refine identify_coordinates _ (clock_split B Q hg hs) q _ (orbit_dense live) ?_ x
  intro t
  change ∀ᵐ p ∂μ₀, traceCoordinates B Q hg hs (RealTime.act t seed) p =
    (((1+|time p|)^4:ℝ):ℂ) * RealTime.act t seed (time p)
  rw [coordinates_seed]
  let z := Frequency.S.base (Frequency.law R src)
  filter_upwards [move_ae (Frequency.law R src) (event 0 t) z,
    Frequency.S.base_ae (Frequency.law R src),q.ae (RealTime.act_ae t seed),
    q.ae (UV.source_ae live)] with p shift one act val
  change move (Frequency.law R src) (event 0 t) z p = _
  change z p = 1 at one
  change seed (time p) = _ at val
  rw [shift,one,mul_one,clock_wave,act,val,UV.kernelFour,mul_left_comm,
    ← Complex.ofReal_mul,mul_inv_cancel₀ (by positivity),Complex.ofReal_one,mul_one]

set_option maxHeartbeats 600000 in
theorem trace_transport (a : Moves) (x : X) :
    traceEmbedding B Q hg hs (translation μ₀ (event a 0) (traceCoordinates B Q hg hs x)) =
      Tangent.kept B Q a x := by
  let J := traceCoordinates B Q hg hs
  let E := traceEmbedding B Q hg hs
  let A := E.toContinuousLinearMap.comp J
  have no_shift : E (J x) = Tangent.kept B Q 0 x := by
    let live := UV.critical_energy hg hs S.pair.axial S.pair.spectral
    refine (orbit_dense live).induction_on (p := fun y => A y = Tangent.kept B Q 0 y) x
      (isClosed_eq A.continuous (Tangent.kept B Q 0).continuous) ?_
    intro c
    have basic (t : ℝ) : A (RealTime.act t (UV.source live)) =
        Tangent.kept B Q 0 (RealTime.act t (UV.source live)) :=
      (congrArg E (coordinates_seed B Q hg hs t)).trans (embed_seed B Q hg hs t)
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,basic]
  exact (Frequency.embed_shift R src (event a 0) (J x)).trans
    ((congrArg ((R).operator (event a 0)) no_shift).trans (Tangent.shift B Q a x))

open Source.PhysicalTube (restoreJoint phase)

def separation (a b : Moves) := spatial (event b 0) - spatial (event a 0)

private theorem spatial_phase (a b : Moves) (p : Spacetime) :
    phase (separation a b) p =
      star (wave (event a 0) p) * wave (event b 0) p := by
  have zero (u : Moves) : time (event u 0) = 0 := by
    change event u 0 (Fin.last 3) = 0
    simp only [event,Fin.snoc_last]
  simp only [phase,separation,inner_sub_right,wave,Frequency.Boost.split_inner,zero,
    mul_zero,add_zero,Complex.star_def,← Complex.exp_conj,← Complex.exp_add,
    map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  congr 1
  ring

private theorem density_pair (a b : Moves) (p : Spacetime) (x y : ℂ) :
    let c := (((1+|time p|)^4:ℝ):ℂ)
    ⟪wave (event a 0) p * (c*x),wave (event b 0) p * (c*y)⟫_ℂ =
      ((1+|time p|)^8:ℝ) • (⟪x,y⟫_ℂ * phase (separation a b) p) := by
  dsimp only
  simp only [spatial_phase,Complex.real_smul,RCLike.inner_apply,Complex.star_def,
    map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

private theorem coordinates_pair {ρ : Measure ℝ} {μ : Measure Spacetime}
    (J : TraceSpace ρ →L[ℂ] Lp ℂ 2 μ)
    (formula : ∀ x, ∀ᵐ p ∂μ, J x p = (((1+|time p|)^4:ℝ):ℂ) * x (time p))
    (a b : Moves) (x y : TraceSpace ρ) :
    let f := fun p : Spacetime => ⟪x (time p),y (time p)⟫_ℂ * phase (separation a b) p
    Integrable f (restoreJoint μ) ∧
    ⟪translation μ (event a 0) (J x),translation μ (event b 0) (J y)⟫_ℂ =
      ∫ p, f p ∂restoreJoint μ := by
  intro f
  let u := translation μ (event a 0) (J x)
  let v := translation μ (event b 0) (J y)
  let w := fun p : Spacetime => ENNReal.ofReal ((1+|time p|)^8)
  have mw : Measurable w := by
    unfold w
    exact (continuous_const.add Source.PhysicalTube.time_cont.abs |>.pow 8).measurable.ennreal_ofReal
  have fin : ∀ᵐ p ∂μ, w p < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq : ∀ᵐ p ∂μ, ⟪u p,v p⟫_ℂ = (w p).toReal • f p := by
    filter_upwards [move_ae μ (event a 0) (J x),move_ae μ (event b 0) (J y),
      formula x,formula y] with p l r hx hy
    change ⟪move μ (event a 0) (J x) p,move μ (event b 0) (J y) p⟫_ℂ = _
    rw [l,r,hx,hy,density_pair]
    unfold w
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [restoreJoint,integrable_withDensity_iff_integrable_smul' mw fin,
    integral_withDensity_eq_integral_toReal_smul mw fin]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u v).congr eq,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae eq

/-- All pairs of retained trace vectors, with independent spatial origins,
are integrated against the same undamped four-momentum measure. -/
theorem trace_pair (a b : Moves) (x y : X) :
    let f := fun p : Spacetime => ⟪x (time p),y (time p)⟫_ℂ * phase (separation a b) p
    Integrable f (restoreJoint μ₀) ∧
    ⟪Tangent.kept B Q a x,Tangent.kept B Q b y⟫_ℂ = ∫ p, f p ∂restoreJoint μ₀ := by
  intro f
  obtain ⟨int,eq⟩ := coordinates_pair (traceCoordinates B Q hg hs) (trace_coordinates B Q hg hs)
    a b x y
  refine ⟨int,?_⟩
  rw [← trace_transport B Q hg hs a x,← trace_transport B Q hg hs b y]
  exact (embedded_pair R src
    (translation μ₀ (event a 0) (traceCoordinates B Q hg hs x))
    (translation μ₀ (event b 0) (traceCoordinates B Q hg hs y))).trans eq

def spatialIntegrand (a b : Moves) (r t : ℝ) (p : Spacetime) :=
  (Real.exp (-(r+t)*time p) : ℂ) * phase (separation a b) p

theorem heat_pair_integral (a b : Moves) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Integrable (spatialIntegrand a b r t) (restoreJoint μ₀) ∧
    ⟪Tangent.kept B Q a (traceState B.E.cut hr),Tangent.kept B Q b (traceState B.E.cut ht)⟫_ℂ =
      ∫ p, spatialIntegrand a b r t p ∂restoreJoint μ₀ := by
  let x := traceState B.E.cut hr
  let y := traceState B.E.cut ht
  have q : Measure.QuasiMeasurePreserving time (restoreJoint μ₀) S.spectrum :=
    (projected_clock B Q hg hs).mono_left (withDensity_absolutelyContinuous _ _)
  have eq : ∀ᵐ p ∂restoreJoint μ₀, ⟪x (time p),y (time p)⟫_ℂ * phase (separation a b) p =
      spatialIntegrand a b r t p := by
    filter_upwards [q.ae (traceState_ae B.E.cut hr),q.ae (traceState_ae B.E.cut ht)]
      with p l k
    unfold x y
    rw [l,k,spatialIntegrand,timeFactor,timeFactor,RCLike.inner_apply,Complex.conj_ofReal,
      ← Complex.ofReal_mul,← Real.exp_add]
    rw [show -t*time p + -r*time p = -(r+t)*time p by ring]
  obtain ⟨int,val⟩ := trace_pair B Q hg hs a b x y
  exact ⟨int.congr eq,val.trans (integral_congr_ae eq)⟩

include B Q hg hs in
/-- The same reconstruction applies to any joint read on the thread,
including those obtained after independent cofinal refinements. -/
theorem spatial_kernel {d : Thread (Fine.forgetGrid g s)} {data}
    (h : JointRead d m o data) {a b : Moves} (sep : Tangent.Apart a b) (i j : ℕ) :
    S.kernel (positions a b i j) =
      ∫ p, spatialIntegrand a b (times i).val (times j).val p ∂restoreJoint data.2 := by
  have read : JointRead d m o
      ((Tangent.visible B Q hg hs + Tangent.fixed B Q hg hs,Tangent.hidden B Q hg hs),μ₀) := by
    refine ⟨native_samples B Q hg hs d,?_⟩
    rw [Tangent.partition B Q hg hs]
    exact momentum_read B Q hg hs d
  rw [joint_unique h read]
  exact (projected B Q hs (Tangent.generic_of_apart sep i j)).symm.trans
    (heat_pair_integral B Q hg hs a b (times i).property (times j).property).2

theorem restored_atom : (restoreJoint μ₀).real {0} = Source.stationaryWeight B Q hg hs := by
  rw [Measure.real,restoreJoint,withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton,show time (0:Spacetime) = 0 from rfl,abs_zero,add_zero,
    one_pow,ENNReal.ofReal_one,one_mul,projectedLaw,← Source.law_split,Measure.add_apply]
  change (Frequency.law (Connected.dynamics R) (Source.vector B Q hg hs) {0} +
    Frequency.law R (constantPart R src) {0}).toReal = _
  rw [source_origin_null,zero_add]
  have h := Frequency.projection_norm (constantPart R src) (Frequency.joint R)
    (measurableSet_singleton 0)
  change ‖Frequency.cut R {0} (constantPart R src)‖^2 =
    (Frequency.law R (constantPart R src)).real {0} at h
  rw [Frequency.invariant_atom _ _ (part_fixed R src)] at h
  exact h.symm

/-- Reflection sends the two positive time widths to the ordered pair
(-r,t). The sole difference between the lattice value and the connected
analytic continuation is the stationary contribution. -/
theorem spatial_root (c : ℝ) {a b : Moves} (sep : Tangent.Apart a b) (i j : ℕ) :
    let r := (times i).val
    let t := (times j).val
    Source.PhysicalTube.continuation B Q hg hs c
      ![((-r:ℝ):ℂ)*Complex.I,(t:ℂ)*Complex.I] ![spatial (event a 0),spatial (event b 0)] =
      (c:ℂ)^2 * (S.kernel (positions a b i j) - (Source.stationaryWeight B Q hg hs:ℂ)) := by
  intro r t
  let f := spatialIntegrand a b r t
  have zero : f 0 = 1 := by
    have z : spatial (0:Spacetime) = 0 := by ext k; rfl
    simp [f,spatialIntegrand,phase,z,show time (0:Spacetime) = 0 from rfl]
  obtain ⟨int,val⟩ := heat_pair_integral B Q hg hs a b (times i).property (times j).property
  have read : S.kernel (positions a b i j) = ∫ p, f p ∂restoreJoint μ₀ :=
    (projected B Q hs (Tangent.generic_of_apart sep i j)).symm.trans val
  have off : (restoreJoint μ₀).restrict {0}ᶜ = Source.PhysicalTube.momentum B Q hg hs := by
    rw [restoreJoint,restrict_withDensity (measurableSet_singleton _).compl]
    exact congrArg restoreJoint (connected_law B Q hg hs)
  have eq := integral_add_compl (f := f) (measurableSet_singleton (0:Spacetime)) int
  rw [integral_singleton,zero,restored_atom,Complex.real_smul,mul_one,off,← read] at eq
  rw [Source.PhysicalTube.imaginary,sub_neg_eq_add,add_comm t r]
  exact congrArg (fun z => (c:ℂ)^2 * z) (eq_sub_of_add_eq' eq)

def orderedPlacement (a b : Moves) (i j : ℕ) : Points 2 :=
  WithLp.toLp 2 ![event a (-(times i).val),event b (times j).val]

theorem ordered_root (c : ℝ) {a b : Moves} (sep : Tangent.Apart a b) (i j : ℕ) :
    let x := orderedPlacement a b i j
    StrictMono (fun k => time (x k)) ∧
    Source.PhysicalTube.continuation B Q hg hs c
      (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) =
      (c:ℂ)^2 * (S.kernel x - (Source.stationaryWeight B Q hg hs:ℂ)) := by
  intro x
  have clock (u : Moves) (t : ℝ) : time (event u t) = t := by
    change event u t (Fin.last 3) = t
    simp only [event,Fin.snoc_last]
  have site (u : Moves) (t : ℝ) : spatial (event u t) = spatial (event u 0) := by
    ext d
    change event u t d.castSucc = event u 0 d.castSucc
    simp only [event,Fin.snoc_castSucc]
  constructor
  · intro k l h
    have e : k = 0 := by omega
    have d : l = 1 := by omega
    subst k l
    change time (event a (-(times i).val)) < time (event b (times j).val)
    rw [clock,clock]
    exact (neg_neg_of_pos (times i).property).trans (times j).property
  have same : S.kernel (positions a b i j) = S.kernel x := by
    apply S.pair.symmetry _ _ (Tangent.generic_of_apart sep i j) (Equiv.refl _)
    intro d
    change |event b (times j).val d - event a (-(times i).val) d| =
      |event b (-(times j).val) d - event a (times i).val d|
    refine Fin.lastCases ?_ (fun k => ?_) d <;>
      simp only [event,Fin.snoc_last,Fin.snoc_castSucc]
    rw [show -(times j).val - (times i).val = -((times j).val - -(times i).val) by ring,abs_neg]
  have z : Hierarchy.imaginaryTimes x =
      ![((-(times i).val:ℝ):ℂ)*Complex.I,((times j).val:ℂ)*Complex.I] := by
    funext k
    fin_cases k
    · exact congrArg (fun t : ℝ => (t:ℂ)*Complex.I) (clock a (-(times i).val))
    · exact congrArg (fun t : ℝ => (t:ℂ)*Complex.I) (clock b (times j).val)
  have y : Hierarchy.spatialPoints x = ![spatial (event a 0),spatial (event b 0)] := by
    funext k
    fin_cases k
    · exact site a (-(times i).val)
    · exact site b (times j).val
  rw [z,y,← same]
  exact spatial_root B Q hg hs c sep i j

/-- The restored kernel and the connected continuation use the same observations.
The stationary atom is subtracted once, after the two spatial shifts. -/
def SpatialRead (d : Thread (Fine.forgetGrid g s)) : Prop :=
  (∀ data, JointRead d m o data → ∀ a b : Moves, Tangent.Apart a b → ∀ i j,
      S.kernel (positions a b i j) =
        ∫ p, spatialIntegrand a b (times i).val (times j).val p ∂restoreJoint data.2) ∧
  ∀ c : ℝ, ∀ a b : Moves, Tangent.Apart a b → ∀ i j,
    let x := orderedPlacement a b i j
    StrictMono (fun k => time (x k)) ∧
    Source.PhysicalTube.continuation B Q hg hs c
      (Hierarchy.imaginaryTimes x) (Hierarchy.spatialPoints x) =
      (c:ℂ)^2 * (S.kernel x - (Source.stationaryWeight B Q hg hs:ℂ))

theorem spatial_readings (d : Thread (Fine.forgetGrid g s)) : SpatialRead B Q hg hs d :=
  ⟨fun _ h _ _ sep => spatial_kernel B Q hg hs h sep,
    fun c _ _ sep => ordered_root B Q hg hs c sep⟩

end
end Foundations.Logic.Survival.ExactWilson.Modular

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.trace_coordinates
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.trace_transport
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.trace_pair
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.heat_pair_integral
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.spatial_kernel
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.restored_atom
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.spatial_root
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.ordered_root
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.spatial_readings
