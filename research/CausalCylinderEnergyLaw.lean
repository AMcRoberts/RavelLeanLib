import research.CausalCylinderBands
import Mathlib.MeasureTheory.Function.SimpleFuncDense

namespace NativePisotInterface.Singular.Past.Wilson.Energy
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  (hs : 0 < slope) {s : Set ℝ}
local notation "E" => CrossTime.sectorSpace B
open Foundations.Substitutions.YangMills.Spectral (projection)

include hs in
theorem band_full : band B Set.univ = ContinuousLinearMap.id ℂ E := by
  apply sector_ext B
  intro a x
  rw [band_at B hs MeasurableSet.univ,Foundations.Substitutions.YangMills.Spectral.full]
  rfl

theorem band_inner (s : Set ℝ) (x : E) :
    ⟪x,band B s x⟫_ℂ = ((‖band B s x‖^2 : ℝ):ℂ) := by
  let V := (discarded B s)ᗮ
  let : V.HasOrthogonalProjection := complementProjection B s
  have mem : band B s x ∈ V := by
    unfold band
    exact Submodule.starProjection_apply_mem _ _
  have h := V.starProjection_inner_eq_zero x (band B s x) mem
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).trans ((inner_self_eq_norm_sq_to_K _).trans
    (Complex.ofReal_pow _ _).symm)

open scoped Function in
include hs in
theorem energy_sum (x : E) (U : ℕ → Set ℝ) (meas : ∀ i, MeasurableSet (U i))
    (dis : Pairwise (Disjoint on U)) :
    HasSum (fun i => ‖band B (U i) x‖^2) (‖band B (⋃ i, U i) x‖^2) := by
  have sum := band_additive B hs U meas dis x
  have h := ((innerSL ℂ x).continuous.tendsto _).comp sum
  have e (s : Set ℝ) : (⟪x,band B s x⟫_ℂ).re = ‖band B s x‖^2 := by
    rw [band_inner,Complex.ofReal_re]
  have real := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def,map_sum,innerSL_apply_apply,Complex.re_sum,e] at real
  exact real

def law (x : E) : Measure ℝ := Measure.ofMeasurable
  (fun s _ => ENNReal.ofReal (‖band B s x‖^2))
  (by rw [(band_zero B hs MeasurableSet.empty).mpr (measure_empty),zero_apply,
    norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero])
  (by
    intro U meas dis
    have sum := energy_sum B hs x U meas dis
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) sum.summable,sum.tsum_eq])

theorem law_apply (x : E) (h : MeasurableSet s) :
    law B hs x s = ENNReal.ofReal (‖band B s x‖^2) := by
  rw [law,Measure.ofMeasurable_apply _ h]

instance finite (x : E) : IsFiniteMeasure (law B hs x) where
  measure_univ_lt_top := by rw [law_apply B hs x MeasurableSet.univ]; exact ENNReal.ofReal_lt_top

theorem total (x : E) : (law B hs x).real Set.univ = ‖x‖^2 := by
  rw [Measure.real,law_apply B hs x MeasurableSet.univ,band_full B hs,
    ContinuousLinearMap.id_apply,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem diagonal_identity (x : E) (h : MeasurableSet s) :
    ((law B hs x).real s : ℂ) = ⟪x,band B s x⟫_ℂ := by
  rw [Measure.real,law_apply B hs x h,ENNReal.toReal_ofReal (sq_nonneg _),band_inner]

theorem energy_nonnegative (x : E) : law B hs x (Set.Iio 0) = 0 := by
  rw [law_apply B hs x measurableSet_Iio,(band_zero B hs measurableSet_Iio).mpr B.E.hn]
  simp


theorem band_adjoint (s : Set ℝ) : (band B s).adjoint = band B s := by
  let := complementProjection B s
  exact isSelfAdjoint_starProjection (discarded B s)ᗮ

theorem invariant (Q : Translation B) (a : Γ) (t : ℝ) (x : E) :
    law B hs (Q.op a t x) = law B hs x := by
  ext s meas
  rw [law_apply B hs _ meas,law_apply B hs _ meas,← band_commutes B hs Q meas,
    (Q.op a t).norm_map]

theorem ac (x : E) : law B hs x ≪ S.spectrum := by
  apply Measure.AbsolutelyContinuous.mk
  intro s meas zero
  rw [law_apply B hs x meas,(band_zero B hs meas).mpr zero]
  simp

def simpleAction (f : SimpleFunc ℝ ℂ) : E →L[ℂ] E :=
  ∑ c ∈ f.range, c • band B (f ⁻¹' {c})

theorem simple_integral (f : SimpleFunc ℝ ℂ) (x : E) :
    (∫ t, f t ∂law B hs x) = ⟪x,simpleAction B f x⟫_ℂ := by
  rw [f.integral_eq_sum f.integrable_of_isFiniteMeasure,simpleAction,
    sum_apply,inner_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_apply,inner_smul_right,Complex.real_smul,
    diagonal_identity B hs x (f.measurableSet_fiber c),mul_comm]

include hs in
theorem simple_norm (f : SimpleFunc ℝ ℂ) (unit : ∀ t, ‖f t‖ = 1) (x : E) :
    ‖simpleAction B f x‖ = ‖x‖ := by
  let R := fun c : ℂ => f ⁻¹' {c}
  have dis : (↑f.range : Set ℂ).PairwiseDisjoint R := by
    intro c _ d _ ne
    exact Set.disjoint_left.mpr fun _ h k => ne (Eq.trans (Eq.symm h) k)
  have cover : ⋃ c ∈ f.range, R c = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact Set.mem_iUnion₂.mpr ⟨f t,f.mem_range_self t,rfl⟩
  have meas (c : ℂ) : MeasurableSet (R c) := f.measurableSet_fiber c
  let y := fun c : ℂ => c • band B (R c) x
  have off {c d} (hc : c ∈ f.range) (hd : d ∈ f.range) (ne : c ≠ d) :
      ⟪y c,y d⟫_ℂ = 0 := by
    have h := band_inter B hs (meas c) (meas d)
    rw [Set.disjoint_iff_inter_eq_empty.mp (dis hc hd ne),
      (band_zero B hs MeasurableSet.empty).mpr (measure_empty)] at h
    refine (inner_smul_left (band B (R c) x) (y d) c).trans ?_
    have orth := ContinuousLinearMap.adjoint_inner_right (band B (R c)) x (band B (R d) x)
    rw [band_adjoint,← ContinuousLinearMap.comp_apply,h,zero_apply,inner_zero_right] at orth
    have b := inner_smul_right (band B (R c) x) (band B (R d) x) d
    rw [← orth,mul_zero] at b
    exact (congrArg (_ * ·) b).trans (mul_zero _)
  have diag (c : ℂ) (hc : c ∈ f.range) : ‖y c‖^2 = (law B hs x).real (R c) := by
    obtain ⟨t,rfl⟩ := f.mem_range.mp hc
    rw [Measure.real,law_apply B hs x (meas _),ENNReal.toReal_ofReal (sq_nonneg _)]
    unfold y
    rw [norm_smul,unit,one_mul]
  have eq : simpleAction B f x = ∑ c ∈ f.range, y c := by
    rw [simpleAction,sum_apply]
    rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [eq,← total B hs x,← cover,measureReal_biUnion_finset dis (fun c _ => meas c)]
  rw [@norm_sq_eq_re_inner ℂ _ _ _,sum_inner,map_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem c hc,← norm_sq_eq_re_inner (𝕜 := ℂ),diag c hc]
  exact fun d hd ne => off hc hd ne.symm


open RealTime
variable {ρ : Measure ℝ}

def simpleTrace (f : SimpleFunc ℝ ℂ) (x : TraceSpace ρ) :=
  ∑ c ∈ f.range, c • projection ρ (f ⁻¹' {c}) x

theorem simpleTrace_ae (f : SimpleFunc ℝ ℂ) (x : TraceSpace ρ) :
    ∀ᵐ t ∂ρ, simpleTrace f x t = f t * x t := by
  let p := fun c : ℂ => projection ρ (f ⁻¹' {c}) x
  have each (c : ℂ) : ∀ᵐ t ∂ρ, (c • p c : TraceSpace ρ) t =
      c * (f ⁻¹' {c}).indicator x t := by
    filter_upwards [Lp.coeFn_smul c (p c),
      Foundations.Substitutions.YangMills.Spectral.read ρ (f.measurableSet_fiber c) x]
      with t a b
    rw [a,Pi.smul_apply,smul_eq_mul]
    exact congrArg (c * ·) b
  have all := (ae_ball_iff f.range.countable_toSet).mpr (fun c _ => each c)
  filter_upwards [all,Lp.coeFn_finsetSum f.range (fun c => c • p c)] with t h eq
  change (∑ c ∈ f.range, c • p c : TraceSpace ρ) t = _
  rw [eq,Finset.sum_apply,Finset.sum_eq_single_of_mem (f t) (f.mem_range_self t)]
  · exact (h _ (f.mem_range_self t)).trans (by rw [Set.indicator_of_mem (by rfl : t ∈ f ⁻¹' {f t})])
  intro c hc ne
  exact (h c hc).trans (by rw [Set.indicator_of_notMem (show t ∉ f ⁻¹' {c} from ne.symm),mul_zero])

include hs in
theorem simple_at (f : SimpleFunc ℝ ℂ) (a : Γ) (x : TraceSpace S.spectrum) :
    simpleAction B f (includeAt B a x) = includeAt B a (simpleTrace f x) := by
  rw [simpleAction,sum_apply,simpleTrace,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_apply,band_at B hs (f.measurableSet_fiber c),map_smul]

def unitCircle : Set ℂ := {z | ‖z‖ = 1}

theorem phase_meas (v : ℝ) : Measurable (phase v) := by
  have c : Continuous (phase v) := by unfold phase; fun_prop
  exact c.measurable

def levels (v : ℝ) (n : ℕ) : SimpleFunc ℝ ℂ :=
  SimpleFunc.approxOn (phase v) (phase_meas v) unitCircle 1 (by exact norm_one) n

theorem level_unit (v : ℝ) (n : ℕ) (t : ℝ) : ‖levels v n t‖ = 1 :=
  SimpleFunc.approxOn_mem (phase_meas v) (show (1:ℂ) ∈ unitCircle from norm_one) n t

theorem level_limit (v t : ℝ) : Tendsto (fun n => levels v n t) atTop (𝓝 (phase v t)) :=
  SimpleFunc.tendsto_approxOn (phase_meas v) (show (1:ℂ) ∈ unitCircle from norm_one)
    (subset_closure (show phase v t ∈ unitCircle from phase_one _ _))

theorem trace_limit (v : ℝ) (x : TraceSpace ρ) :
    Tendsto (fun n => simpleTrace (levels v n) x) atTop (𝓝 (act v x)) := by
  let F := fun (n : ℕ) (t : ℝ) => ‖levels v n t*x t - phase v t*x t‖^2
  have val (n) : ‖simpleTrace (levels v n) x - act v x‖^2 = ∫ t, F n t ∂ρ := by
    rw [UV.trace_norm_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (simpleTrace (levels v n) x) (act v x),
      simpleTrace_ae (levels v n) x,act_ae v x] with t a b c
    rw [a,Pi.sub_apply,b,c]
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)
  have z : Tendsto (fun n => ∫ t, F n t ∂ρ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ρ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => 4*‖x t‖^2) _ _
      (h.const_mul 4)
    · refine Eventually.of_forall fun t => ?_
      have l := (((level_limit v t).mul_const (x t)).sub_const (phase v t*x t)).norm.pow 2
      rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at l
      exact l
    · refine Eventually.of_forall fun n => ?_
      have a := (levels v n).measurable.aestronglyMeasurable (μ := ρ)
      exact ((a.mul (Lp.aestronglyMeasurable x)).sub
        (RealTime.mem v x).aestronglyMeasurable).norm.pow 2
    refine Eventually.of_forall fun n => Eventually.of_forall fun t => ?_
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have le := norm_sub_le (levels v n t*x t) (phase v t*x t)
    rw [norm_mul,norm_mul,phase_one,level_unit,one_mul,← two_mul] at le
    exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (by ring)
  rw [integral_zero] at z
  have l := z.sqrt
  rw [Real.sqrt_zero] at l
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact l.congr fun n => by rw [← val,Real.sqrt_sq (norm_nonneg _)]


include hs in
theorem sector_limit (Q : Translation B) (v : ℝ) (x : E) :
    Tendsto (fun n => simpleAction B (levels v n) x) atTop (𝓝 (Q.op 0 v x)) := by
  let U := fun n => simpleAction B (levels v n)
  have pt (i : ℕ) : Tendsto (fun n => U n (points B i)) atTop (𝓝 (Q.op 0 v (points B i))) := by
    unfold U points
    simp_rw [simple_at B hs,Q.placed,add_zero]
    exact ((includeAt B _).continuous.tendsto _).comp (trace_limit v _)
  have finite (f : ℕ →₀ ℂ) :
      Tendsto (fun n => U n (Finsupp.linearCombination ℂ (points B) f)) atTop
        (𝓝 (Q.op 0 v (Finsupp.linearCombination ℂ (points B) f))) := by
    simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact tendsto_finsetSum _ fun i _ => (pt i).const_smul (f i)
  have norm (n : ℕ) (x y : E) : dist (U n x) (U n y) = dist x y := by
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact simple_norm B hs _ (level_unit v n) _
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have p : 0 < ε / 3 := div_pos ep (by norm_num)
  obtain ⟨_,⟨f,rfl⟩,near⟩ := Metric.mem_closure_iff.mp (points_dense B x) (ε/3) p
  let z := Finsupp.linearCombination ℂ (points B) f
  filter_upwards [Metric.tendsto_nhds.mp (finite f) (ε/3) p] with n step
  have first := (norm n x z).trans_lt near
  have last : dist (Q.op 0 v z) (Q.op 0 v x) < ε/3 := by
    rw [dist_eq_norm,← map_sub,(Q.op 0 v).norm_map,← dist_eq_norm,dist_comm]
    exact near
  exact (dist_triangle4 _ (U n z) (Q.op 0 v z) _).trans_lt
    ((add_lt_add (add_lt_add first step) last).trans_eq (by ring))

theorem time_representation (Q : Translation B) (v : ℝ) (x : E) :
    charFun (law B hs x) v = ⟪x,Q.op 0 v x⟫_ℂ := by
  have lim : Tendsto (fun n => ∫ t, levels v n t ∂law B hs x) atTop
      (𝓝 (∫ t, phase v t ∂law B hs x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) _ _
      (integrable_const _)
    · exact Eventually.of_forall (level_limit v)
    · exact Eventually.of_forall fun n => (levels v n).measurable.aestronglyMeasurable
    exact Eventually.of_forall fun n => Eventually.of_forall fun t => (level_unit v n t).le
  have eq : charFun (law B hs x) v = ∫ t, phase v t ∂law B hs x := by
    rw [charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with t
    rw [phase,mul_right_comm]
  rw [eq]
  refine tendsto_nhds_unique lim ?_
  apply ((innerSL ℂ x).continuous.tendsto _ |>.comp (sector_limit B hs Q v x)).congr
  exact fun n => (simple_integral B hs (levels v n) x).symm


theorem stationary_iff (Q : Translation B) (x : E) :
    (∀ t : ℝ, Q.op 0 t x = x) ↔ law B hs x ({0}ᶜ : Set ℝ) = 0 := by
  let μ := law B hs x
  constructor
  · intro fix
    have eq : μ = μ.map ((0:ℝ) * ·) := by
      apply Measure.ext_of_charFun
      funext t
      rw [charFun_map_mul,zero_mul]
      unfold μ
      rw [time_representation B hs Q,time_representation B hs Q,fix,fix]
    change μ _ = 0
    rw [eq,Measure.map_apply (by fun_prop) (measurableSet_singleton _).compl]
    simp
  intro support t
  have eq : μ.map ((0:ℝ) * ·) = μ := by
    have h : ∀ᵐ u : ℝ ∂μ, u = 0 := support
    have agree : ((0:ℝ) * ·) =ᵐ[μ] id := h.mono fun u hu => (zero_mul _).trans hu.symm
    exact (Measure.map_congr agree).trans Measure.map_id
  have char := charFun_map_mul (μ := μ) 0 t
  rw [eq,zero_mul] at char
  unfold μ at char
  rw [time_representation B hs Q,time_representation B hs Q,Q.zero] at char
  have zero : ‖x - Q.op 0 t x‖^2 = 0 := by
    rw [@norm_sub_sq ℂ _ _ _,char,(Q.op 0 t).norm_map]
    erw [← @norm_sq_eq_re_inner ℂ _ _ _ _ x]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp zero))).symm

include hs in
theorem stationary_projection (Q : Translation B) (x : E) :
    (∀ t : ℝ, Q.op 0 t x = x) ↔ band B {0} x = x := by
  rw [stationary_iff B hs Q]
  have h : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  constructor
  · intro support
    have same : (law B hs x).real {0} = ‖x‖^2 := by
      rw [← total B hs x,Measure.real,Measure.real,← measure_add_measure_compl h,
        support,add_zero]
    have proj : ‖band B {0} x‖^2 = ‖x‖^2 := by
      rw [Measure.real,law_apply B hs x h,ENNReal.toReal_ofReal (sq_nonneg _)] at same
      exact same
    have zero : ‖x - band B {0} x‖^2 = 0 := by
      rw [@norm_sub_sq ℂ _ _ _,band_inner,proj]
      change ‖x‖^2 - 2*((‖x‖^2 : ℝ):ℂ).re + ‖x‖^2 = 0
      rw [Complex.ofReal_re]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp zero))).symm
  intro fix
  have vanish := band_inter B hs h.compl h
  rw [Set.compl_inter_self,(band_zero B hs MeasurableSet.empty).mpr (measure_empty)] at vanish
  have z := DFunLike.congr_fun vanish x
  rw [ContinuousLinearMap.comp_apply,fix,zero_apply] at z
  rw [law_apply B hs x h.compl,z]
  simp

include hs in
theorem no_stationary_iff (Q : Translation B) :
    (∀ x : E, (∀ t : ℝ, Q.op 0 t x = x) → x = 0) ↔ S.spectrum {0} = 0 := by
  have h : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  rw [← band_zero B hs h]
  constructor
  · intro none
    apply ContinuousLinearMap.ext
    intro x
    have idem := band_inter B hs h h
    rw [Set.inter_self] at idem
    exact none _ ((stationary_projection B hs Q _).mpr (DFunLike.congr_fun idem x))
  intro vanish x fix
  exact ((stationary_projection B hs Q x).mp fix).symm.trans
    (by rw [vanish,zero_apply])

end
end NativePisotInterface.Singular.Past.Wilson.Energy

#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.band_full
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.energy_sum
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.total
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.diagonal_identity
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.energy_nonnegative
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.band_adjoint
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.invariant
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.ac
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.simple_norm
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.trace_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.sector_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.time_representation
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.stationary_iff
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.stationary_projection
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.no_stationary_iff
