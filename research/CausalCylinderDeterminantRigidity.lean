import research.CausalCylinderCriticalSpectrum
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section
namespace Rigidity

variable {ρ : Measure ℝ} {t D : ℝ}
local notation "F₁" => SpectralBalance.first

def drift (ρ : Measure ℝ) (t : ℝ) := 8 - t * F₁ ρ t / energyRead ρ t
def spread (D : ℝ) (ρ : Measure ℝ) (t : ℝ) := D / (curve ρ t)^2
def entropy (z : ℝ) := z - 8 - 8*Real.log (z/8)
def score (D : ℝ) (ρ : Measure ℝ) (t : ℝ) := drift ρ t ^ 2 + entropy (spread D ρ t)

theorem entropy_nn {z : ℝ} (zp : 0 < z) : 0 ≤ entropy z := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < z/8 by positivity))
    (show (0:ℝ) ≤ 8 by norm_num)
  exact sub_nonneg.mpr (h.trans_eq (by ring))

theorem dilation_first (tp : 0 < t) :
    F₁ (rescale ρ t) 1 = t^9 * F₁ ρ t := by
  rw [SpectralBalance.first,rescale,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos tp 8).le,
    integral_map (by fun_prop) (by fun_prop),smul_eq_mul,SpectralBalance.first,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun e => ?_
  ring

theorem dilation_second (tp : 0 < t) :
    secondMoment (rescale ρ t) 1 = t^10 * secondMoment ρ t := by
  rw [secondMoment,rescale,integral_smul_measure,ENNReal.toReal_ofReal (pow_pos tp 8).le,
    integral_map (by fun_prop) (by fun_prop),smul_eq_mul,secondMoment,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun e => ?_
  ring

theorem dilation_mass (tp : 0 < t) : energyRead (rescale ρ t) 1 = curve ρ t := by
  rw [rescale_read tp one_pos,one_mul,curve]

theorem dilation_score (tp : 0 < t) : score D (rescale ρ t) 1 = score D ρ t := by
  unfold score spread drift
  rw [curve,one_pow,one_mul,dilation_mass tp,dilation_first tp,one_mul]
  have eq : t^9 * F₁ ρ t / curve ρ t = t * F₁ ρ t / energyRead ρ t := by
    rw [curve,show t^9 * F₁ ρ t = t^8 * (t * F₁ ρ t) by ring,
      mul_div_mul_left _ _ (pow_pos tp 8).ne']
  rw [eq]

theorem drift_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (tp : 0 < t) (rp : 0 < energyRead ρ t)
    (det : (momentGram (rescale ρ t)).det = D) :
    HasDerivAt (drift ρ) ((drift ρ t - 8 + spread D ρ t) / t) t := by
  rw [momentGram,Matrix.det_fin_two_of,dilation_mass tp,dilation_first tp,dilation_second tp] at det
  unfold drift
  refine ((((hasDerivAt_id' t).mul (first_deriv cu hn tp)).div (read_deriv cu hn tp)
    rp.ne').const_sub 8).congr_deriv ?_
  rw [← det]
  simp only [Pi.mul_apply,spread,curve]
  field_simp
  ring

theorem spread_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (tp : 0 < t) (rp : 0 < energyRead ρ t) :
    HasDerivAt (spread D ρ) (-2 * spread D ρ t * drift ρ t / t) t := by
  have cp : 0 < curve ρ t := mul_pos (pow_pos tp 8) rp
  unfold spread
  refine ((hasDerivAt_const t D).div ((curve_deriv cu hn tp).pow 2)
    (pow_pos cp 2).ne').congr_deriv ?_
  norm_num [curve,drift]
  field_simp

theorem score_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (tp : 0 < t) (rp : 0 < energyRead ρ t) (dp : 0 < D)
    (det : (momentGram (rescale ρ t)).det = D) :
    HasDerivAt (score D ρ) (2 * drift ρ t ^ 2 / t) t := by
  have cp : 0 < curve ρ t := mul_pos (pow_pos tp 8) rp
  have sp : 0 < spread D ρ t := div_pos dp (pow_pos cp 2)
  have ds := spread_deriv (D := D) cu hn tp rp
  have logd := (ds.div_const 8).log (show spread D ρ t / 8 ≠ 0 by positivity)
  refine (((drift_deriv cu hn tp rp det).pow 2).add
    ((ds.sub_const 8).sub (logd.const_mul 8))).congr_deriv ?_
  norm_num
  field_simp
  ring

#print axioms score_deriv

theorem nonzero_of_det (det : (momentGram ρ).det = D) (dp : 0 < D) : ρ ≠ 0 := by
  intro z
  subst ρ
  simp [momentGram,Matrix.det_fin_two,energyRead,SpectralBalance.first,secondMoment] at det
  exact dp.ne det

theorem entropy_eq {z : ℝ} (zp : 0 < z) (h : entropy z ≤ 0) : z = 8 := by
  have eq : z/8 = 1 := by
    by_contra ne
    have lt := Real.log_lt_sub_one_of_pos (show 0 < z/8 by positivity) ne
    exact (sub_nonpos.mp h).not_gt ((mul_lt_mul_of_pos_left lt (by norm_num : (0:ℝ)<8)).trans_eq
      (by ring))
  exact (div_eq_iff (by norm_num : (8:ℝ) ≠ 0)).mp eq |>.trans (one_mul _)

theorem maximum_zero (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (nz : ρ ≠ 0) (dp : 0 < D)
    (det : ∀ s, 0 < s → (momentGram (rescale ρ s)).det = D)
    (maximal : ∀ s, 0 < s → score D ρ s ≤ score D ρ 1) :
    score D ρ 1 = 0 := by
  have der (s : ℝ) (sp : 0 < s) := score_deriv cu hn sp (read_pos cu nz sp) dp (det s sp)
  have mono : MonotoneOn (score D ρ) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have xp : 0 < x := interior_subset hx
    rw [(der x xp).deriv]
    exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) xp.le
  have same (s : ℝ) (big : 1 < s) : score D ρ s = score D ρ 1 :=
    le_antisymm (maximal s (one_pos.trans big)) (mono (zero_lt_one : (0:ℝ)<1) (one_pos.trans big) big.le)
  have fixedDrift (s : ℝ) (big : 1 < s) : drift ρ s = 0 := by
    have eq : score D ρ =ᶠ[𝓝 s] (fun _ => score D ρ 1) := by
      filter_upwards [lt_mem_nhds big] with x hx
      exact same x hx
    have z := (der s (one_pos.trans big)).deriv.symm.trans
      (eq.deriv_eq.trans (deriv_const _ _))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((div_eq_zero_iff.mp z).resolve_right (one_pos.trans big).ne')).resolve_left two_ne_zero)
  have q : (0:ℝ) < 2 := zero_lt_two
  have de := drift_deriv cu hn q (read_pos cu nz q) (det _ q)
  have eq : drift ρ =ᶠ[𝓝 2] (fun _ => 0) := by
    filter_upwards [lt_mem_nhds (one_lt_two : (1:ℝ)<2)] with x hx
    exact fixedDrift x hx
  have z := de.deriv.symm.trans (eq.deriv_eq.trans (deriv_const _ _))
  rw [fixedDrift 2 one_lt_two,zero_sub,neg_add_eq_sub,div_eq_zero_iff,
    or_iff_left two_ne_zero,sub_eq_zero] at z
  rw [← same 2 one_lt_two,score,fixedDrift 2 one_lt_two,z,entropy]
  norm_num

#print axioms maximum_zero

#print axioms dilation_first
#print axioms dilation_second

theorem score_nn (dp : 0 < D) (p : 0 < energyRead ρ 1) : 0 ≤ score D ρ 1 := by
  have pos : 0 < curve ρ 1 := mul_pos (pow_pos one_pos 8) p
  exact add_nonneg (sq_nonneg _) (entropy_nn (div_pos dp (pow_pos pos 2)))

theorem mass_of_zero (dp : 0 < D) (p : 0 < energyRead ρ 1) (h : score D ρ 1 ≤ 0) :
    energyRead ρ 1 = Real.sqrt (D/8) := by
  have pos : 0 < curve ρ 1 := mul_pos (pow_pos one_pos 8) p
  have eq := entropy_eq (div_pos dp (pow_pos pos 2))
    ((le_add_of_nonneg_left (sq_nonneg (drift ρ 1))).trans h)
  rw [div_eq_iff (pow_pos pos 2).ne',curve,one_pow,one_mul,mul_comm] at eq
  rw [eq,mul_div_cancel_right₀ _ (by norm_num : (8:ℝ) ≠ 0),Real.sqrt_sq p.le]

variable {μ : Measure ℝ} {U : Ultrafilter ℝ}
  (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
  (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (vis : UV.Physical (energyRead ρ) U μ)

include fine vis in
theorem observed_unit :
    Tendsto (fun r => energyRead (window ρ r) 1) (U : Filter ℝ) (𝓝 (energyRead μ 1)) := by
  refine (vis.2.2.2.2 1 one_pos).congr' ?_
  filter_upwards [fine self_mem_nhdsWithin] with r hr
  exact (window_read hr 1).symm

include cu hn fine vis in
theorem det_transfer :
    Tendsto (fun r => (momentGram (window ρ r)).det) (U : Filter ℝ) (𝓝 (momentGram μ).det) := by
  obtain ⟨l,r⟩ := moment_transfer cu hn fine vis one_pos
  simp only [momentGram,Matrix.det_fin_two_of]
  exact ((observed_unit fine vis).mul r).sub (l.mul l)

def gauge (D : ℝ) (ρ : Measure ℝ) (r : ℝ) := Real.exp (-|score D (window ρ r) 1|)

include cu hn fine vis in
theorem gauge_transfer (dp : 0 < D) (p : 0 < energyRead μ 1) :
    Tendsto (gauge D ρ) (U : Filter ℝ) (𝓝 (Real.exp (-score D μ 1))) := by
  have mass := observed_unit fine vis
  have l := (moment_transfer cu hn fine vis one_pos).1
  have v := ((l.const_mul 1).div mass p.ne').const_sub 8
  have z := (tendsto_const_nhds (x := D)).div ((mass.const_mul ((1:ℝ)^8)).pow 2)
    (pow_pos (mul_pos (pow_pos one_pos 8) p) 2).ne'
  have logd := (z.div_const 8).log (by positivity)
  have h := ((v.pow 2).add ((z.sub_const 8).sub (logd.const_mul 8))).abs.neg.rexp
  unfold gauge
  rw [← abs_of_nonneg (score_nn dp p)]
  exact h

def UniformDet (ρ : Measure ℝ) (D : ℝ) :=
  ∀ σ, UV.LimitMeasure (energyRead ρ) σ → (momentGram σ).det = D

include cu hn in
theorem det_iff (all : HasLimits (energyRead ρ)) :
    UniformDet ρ D ↔
    Tendsto (fun r => (momentGram (window ρ r)).det) (𝓝[>] 0) (𝓝 D) := by
  constructor
  · intro same
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro V vf
    obtain ⟨σ,h⟩ := all V vf
    rw [← same σ ⟨V,vf,h⟩]
    exact det_transfer cu hn vf h
  rintro lim σ ⟨V,vf,h⟩
  exact tendsto_nhds_unique (det_transfer cu hn vf h) (lim.mono_left vf)

#print axioms gauge_transfer
#print axioms det_iff

theorem rescaled_member (all : HasLimits (energyRead ρ))
    (h : UV.LimitMeasure (energyRead ρ) μ) (tp : 0 < t) :
    UV.LimitMeasure (energyRead ρ) (rescale μ t) := by
  obtain ⟨V,vf,phys⟩ := h
  have tf := scaled_fine tp vf
  obtain ⟨σ,sc⟩ := all _ tf
  rw [← rescale_unique tp vf phys sc]
  exact ⟨_,tf,sc⟩

include cu hn in
theorem score_maximum (all : HasLimits (energyRead ρ)) (dp : 0 < D)
    (uniform : UniformDet ρ D) :
    ∃ σ, UV.LimitMeasure (energyRead ρ) σ ∧
      ∀ τ, UV.LimitMeasure (energyRead ρ) τ → score D τ 1 ≤ score D σ 1 := by
  have lower : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (gauge D ρ) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun r => (Real.exp_pos _).le)⟩
  have upper : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (gauge D ρ) :=
    ⟨1,eventually_map.mpr (Eventually.of_forall fun r =>
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))⟩
  have cl := MapClusterPt.liminf upper.isCoboundedUnder_ge lower
  obtain ⟨V,vf,lim⟩ := mapClusterPt_iff_ultrafilter.mp cl
  obtain ⟨σ,phys⟩ := all V vf
  have member : UV.LimitMeasure (energyRead ρ) σ := ⟨V,vf,phys⟩
  have sp := read_pos phys.2.2.1 (nonzero_of_det (uniform σ member) dp) one_pos
  have eq := tendsto_nhds_unique lim (gauge_transfer cu hn vf phys dp sp)
  refine ⟨σ,member,?_⟩
  intro τ mem
  have nz := nonzero_of_det (uniform τ mem) dp
  obtain ⟨Z,zf,zh⟩ := mem
  have tp := read_pos zh.2.2.1 nz one_pos
  have other : MapClusterPt (Real.exp (-score D τ 1)) (𝓝[>] 0) (gauge D ρ) :=
    mapClusterPt_iff_ultrafilter.mpr ⟨Z,zf,gauge_transfer cu hn zf zh dp tp⟩
  have h := other.liminf_le lower
  rwa [eq,Real.exp_le_exp,neg_le_neg_iff] at h

include cu hn in
theorem rigidity (all : HasLimits (energyRead ρ)) (dp : 0 < D)
    (uniform : UniformDet ρ D) :
    UVRead (energyRead ρ) (Real.sqrt (D/8)) := by
  obtain ⟨σ,h,maximal⟩ := score_maximum cu hn all dp uniform
  have stable (s : ℝ) (sp : 0 < s) := rescaled_member all h sp
  have nz := nonzero_of_det (uniform σ h) dp
  obtain ⟨V,vf,phys⟩ := h
  have zero := maximum_zero phys.2.2.1 phys.2.1 nz dp
    (fun s sp => uniform _ (stable s sp))
    (fun s sp => (dilation_score sp).symm.trans_le (maximal _ (stable s sp)))
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro Z zf
  obtain ⟨μ,vis'⟩ := all Z zf
  have mem : UV.LimitMeasure (energyRead ρ) μ := ⟨Z,zf,vis'⟩
  have p := read_pos vis'.2.2.1 (nonzero_of_det (uniform μ mem) dp) one_pos
  have eq := mass_of_zero dp p ((maximal μ mem).trans_eq zero)
  rw [← eq]
  exact (vis'.2.2.2.2 1 one_pos).congr fun r => by simp [UV.blowup]

#print axioms rigidity

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)
local notation "X" => visible B Q hg hs

theorem coefficient (dp : 0 < D) (uniform : UniformDet X D) :
    Tendsto (price S) atTop (𝓝 (Real.sqrt (D/8))) := by
  have sub := visible_le B Q hg hs
  have c : HasEnergyCutoffs X := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have zero : X (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  exact (direct B Q hs hg).mpr
    (rigidity c zero (fun _ fine => component B hg hs fine sub) dp uniform)

#print axioms coefficient

def idx (r : ℝ) := ⌊r⁻¹⌋₊
def mesh (r : ℝ) := radius (idx r)

theorem idx_far : Tendsto idx (𝓝[>] (0:ℝ)) atTop :=
  tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero

theorem mesh_bounds (rp : 0 < t) : mesh t ≤ t ∧ t ≤ mesh t * (1+2*t) := by
  constructor
  · exact (inv_le_comm₀ (by positivity : 0 < (⌊t⁻¹⌋₊:ℝ)+1) rp).mpr (Nat.lt_floor_add_one _).le
  unfold mesh idx radius
  rw [le_inv_mul_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr rp).le) rp.le
  rw [inv_mul_cancel₀ rp.ne'] at e
  rw [add_mul,one_mul]
  exact add_le_add e (le_mul_of_one_le_left rp.le one_le_two)

theorem weight_ratio : Tendsto (fun r => zoomWeight r / zoomWeight (mesh r)) (𝓝[>] 0) (𝓝 1) := by
  have z : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi := ((z.const_mul 2).const_add 1).pow 8
  rw [mul_zero,add_zero,one_pow] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT radius_pos] with r hr
    have le := (mesh_bounds hr.1).1
    exact (one_le_div (zoomWeight_pos (radius_positive _) (le.trans_lt (hr.2.trans_lt radius_lt)))).mpr
      (zoomWeight_mono (radius_positive _) le hr.2)
  filter_upwards [Ioc_mem_nhdsGT radius_pos] with r hr
  obtain ⟨le,high⟩ := mesh_bounds hr.1
  have mp : 0 < mesh r := radius_positive _
  have a := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr.1,hr.2.trans_lt radius_lt⟩)
  have b := Real.log_le_log (inv_pos.mpr hr.1) (inv_anti₀ mp le)
  apply (div_le_iff₀ (zoomWeight_pos mp (le.trans_lt (hr.2.trans_lt radius_lt)))).mpr
  exact (mul_le_mul (pow_le_pow_left₀ hr.1.le high 8) (pow_le_pow_left₀ a.le b 2)
    (sq_nonneg _) (pow_nonneg (hr.1.trans_le high).le _)).trans_eq (by unfold zoomWeight; ring)

/- Rounding the radius keeps the full physical measure on the same filter. -/
include fine in
theorem mesh_physical {H : ℝ → ℝ} (mono : AntitoneOn H (Set.Ioi 0))
    (phys : UV.Physical H U μ) : UV.Physical H (U.map mesh) μ := by
  refine ⟨phys.1,phys.2.1,phys.2.2.1,phys.2.2.2.1,?_⟩
  intro s sp
  change Tendsto _ (Filter.map mesh (U : Filter ℝ)) _
  rw [tendsto_map'_iff]
  have z : Tendsto (fun r : ℝ => r) (U : Filter ℝ) (𝓝 0) :=
    tendsto_id.mono_left (fine.trans nhdsWithin_le_nhds)
  have fix (x : ℝ) (xp : 0 < x) :
      Tendsto (fun r => zoomWeight (mesh r) * H (x*r)) (U : Filter ℝ) (𝓝 (energyRead μ x)) := by
    have h := (weight_ratio.mono_left fine).inv₀ one_ne_zero
    rw [inv_one] at h
    have lim := h.mul (phys.2.2.2.2 x xp)
    rw [one_mul] at lim
    refine lim.congr' ?_
    filter_upwards [fine (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))] with r hr
    rw [UV.blowup,inv_div,← mul_assoc,div_mul_cancel₀ _ (zoomWeight_pos hr.1 hr.2).ne']
  apply tendsto_order.mpr
  constructor
  · intro b lt
    filter_upwards [fine (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),
      (fix s sp).eventually (lt_mem_nhds lt)] with r hr h
    have le := (mesh_bounds hr.1).1
    exact h.trans_le (mul_le_mul_of_nonneg_left (mono (mul_pos sp (radius_positive _))
      (mul_pos sp hr.1) (mul_le_mul_of_nonneg_left le sp.le))
      (zoomWeight_pos (radius_positive _) (le.trans_lt hr.2)).le)
  intro b lt
  have cont := energyRead_continuous phys.2.1 phys.2.2.1 sp
  obtain ⟨q,qs,qp,small⟩ := ((show ∀ᶠ q in 𝓝[<] s, q < s from self_mem_nhdsWithin).and
    (((eventually_gt_nhds sp).filter_mono nhdsWithin_le_nhds).and
      ((cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds lt)))).exists
  have eq := ((z.const_mul 2).const_add 1).const_mul q
  rw [mul_zero,add_zero,mul_one] at eq
  filter_upwards [fine (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),eq.eventually (gt_mem_nhds qs),
    (fix q qp).eventually (gt_mem_nhds small)] with r hr step h
  obtain ⟨le,high⟩ := mesh_bounds hr.1
  have cmp : q*r ≤ s*mesh r := by
    refine (mul_le_mul_of_nonneg_left high qp.le).trans ?_
    rw [mul_comm (mesh r),← mul_assoc]
    exact mul_le_mul_of_nonneg_right step.le (radius_positive _).le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mono (mul_pos qp hr.1)
    (mul_pos sp (radius_positive _)) cmp) (zoomWeight_pos (radius_positive _) (le.trans_lt hr.2)).le) h

#print axioms mesh_physical

def levelDet (ρ : Measure ℝ) (n : ℕ) := (nativeGram ρ n).det

theorem grid_uniform (limit : Tendsto (levelDet X) atTop (𝓝 D)) : UniformDet X D := by
  rintro σ ⟨V,vf,h⟩
  have along := mesh_physical vf (monotone B Q hs hg) h
  let Z := V.map idx
  have far : (Z : Filter ℕ) ≤ atTop := idx_far.mono_left vf
  have vis' : UV.Physical (Source.observed B Q hg hs) (Z.map radius) σ := by
    unfold Z
    rw [Ultrafilter.map_map]
    exact along
  have mat := (transfer_at B Q hg hs far vis').2
  have cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := continuous_id.matrix_det
  exact tendsto_nhds_unique ((cont.tendsto _).comp mat) (limit.mono_left far)

theorem grid_rigidity (dp : 0 < D) (limit : Tendsto (levelDet X) atTop (𝓝 D)) :
    Tendsto (price S) atTop (𝓝 (Real.sqrt (D/8))) ∧
    Tendsto (nativeGram X) atTop (𝓝 (standardGram (Real.sqrt (D/8)))) := by
  have lim := coefficient B Q hg hs dp (grid_uniform B Q hg hs limit)
  exact ⟨lim,fixed_gram B Q hg hs lim⟩

theorem exact_det {a : ℝ} (ap : 0 < a) :
    Tendsto (levelDet X) atTop (𝓝 (8*a^2)) ↔ Tendsto (price S) atTop (𝓝 a) := by
  constructor
  · intro h
    have lim := (grid_rigidity B Q hg hs (by positivity : 0 < 8*a^2) h).1
    rwa [mul_div_cancel_left₀ _ (by norm_num : (8:ℝ) ≠ 0),Real.sqrt_sq ap.le] at lim
  intro h
  have cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.det) := continuous_id.matrix_det
  rw [← standard_det a]
  exact (cont.tendsto _).comp (fixed_gram B Q hg hs h)

#print axioms grid_rigidity
#print axioms exact_det
end Rigidity
end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
open SpaceTime.Source LocalHull LocalHull.Tangent

theorem joint_from_native_det
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        (∃ D : ℝ, 0 < D ∧ Tendsto (Rigidity.levelDet (visible B Q hg hs)) atTop (𝓝 D)) ∧
        ∀ c, ∀ pos : 0 < c, UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) →
          ReadingsAt B Q hg hs L pos) :
    JointExistence := by
  apply joint_from_pairs
  intro g hg
  obtain ⟨s,hs,A,W,h⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,⟨D,dp,lim⟩,build⟩ := h K B Q L
  exact ⟨pay,⟨_,Real.sqrt_pos.mpr (by positivity : 0 < D/8),
    (Rigidity.grid_rigidity B Q hg hs dp lim).1⟩,build⟩

#print axioms joint_from_native_det
end
end NativePisotInterface.Singular.Past.Wilson
