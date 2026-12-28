import research.CausalCylinderVisibleRise

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section

variable {ρ : Measure ℝ} {t : ℝ}

def curve (ρ : Measure ℝ) (t : ℝ) := t^8 * energyRead ρ t

theorem read_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) (tp : 0 < t) :
    HasDerivAt (energyRead ρ) (-SpectralBalance.first ρ t) t := by
  let f := fun s e : ℝ => Real.exp (-s*e)
  let g := fun s e : ℝ => -(e*Real.exp (-s*e))
  have pos : ∀ᵐ e : ℝ ∂ρ, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  have der : HasDerivAt (fun s => ∫ e, f s e ∂ρ) (∫ e, g t e ∂ρ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
      (lt_mem_nhds (half_lt_self tp)) ?_ (energyRead_integrable cu tp)
      (first_integrable cu hn tp).neg.aestronglyMeasurable ?_
      (first_integrable cu hn (half_pos tp)) ?_).2
    · exact Eventually.of_forall fun s => (show Continuous (f s) by unfold f; fun_prop).aestronglyMeasurable
    · filter_upwards [pos] with e he
      intro s hs
      rw [show g s e = -(e*Real.exp (-s*e)) from rfl,norm_neg,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg he (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) he)) he
    · refine Eventually.of_forall fun e s _ => ?_
      unfold f g
      refine ((((hasDerivAt_id' s).neg.mul_const e).exp)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
  unfold g at der
  rw [integral_neg] at der
  exact der

theorem curve_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) (tp : 0 < t) :
    HasDerivAt (curve ρ) (t^7 * (8 * energyRead ρ t - t * SpectralBalance.first ρ t)) t := by
  unfold curve
  refine (((hasDerivAt_id' t).pow 8).mul (read_deriv cu hn tp)).congr_deriv ?_
  norm_num
  ring

theorem critical_first (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (h : IsLocalExtr (curve ρ) 1) :
    SpectralBalance.first ρ 1 = 8 * energyRead ρ 1 := by
  have z := h.deriv_eq_zero
  rw [(curve_deriv cu hn one_pos).deriv,one_pow,one_mul,one_mul,sub_eq_zero] at z
  exact z.symm

#print axioms critical_first

def normalized (G : ℝ → ℝ) (r : ℝ) := zoomWeight r * G r

theorem curve_cluster {G : ℝ → ℝ} {U : Ultrafilter ℝ}
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (h : UV.Physical G U ρ) (tp : 0 < t) :
    MapClusterPt (curve ρ t) (𝓝[>] 0) (normalized G) := by
  refine mapClusterPt_iff_ultrafilter.mpr ⟨U.map (fun r => t*r),scaled_fine tp fine,?_⟩
  change Tendsto _ (Filter.map (fun r => t*r) (U : Filter ℝ)) _
  rw [tendsto_map'_iff]
  have den := ((UV.zoom_ratio tp).mono_left fine).inv₀ (one_div_ne_zero (pow_pos tp 8).ne')
  rw [one_div,inv_inv] at den
  refine (den.mul (h.2.2.2.2 t tp)).congr' ?_
  filter_upwards [fine (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))] with r hr
  simp only [UV.blowup,normalized,Function.comp_apply]
  rw [inv_div,← mul_assoc,div_mul_cancel₀ _ (zoomWeight_pos hr.1 hr.2).ne']

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)

local notation "G" => Source.observed B Q hg hs

theorem observed_range : ∀ᶠ r in 𝓝[>] (0:ℝ), normalized G r ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [Ioc_mem_nhdsGT radius_pos] with r hr
  have wp := (zoomWeight_pos hr.1 (hr.2.trans_lt radius_lt)).le
  have ap : 0 ≤ G r := integral_nonneg fun _ => (Real.exp_pos _).le
  have rest : 0 ≤ Source.omitted B Q hg hs r := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨mul_nonneg wp ap,?_⟩
  have le := (UV.trace_shape hg hs S.pair.axial S.pair.spectral).2.2.2 r hr.1 hr.2
  rw [← Source.clock_identity B Q hg hs hr.1] at le
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right rest)) wp).trans le


def bottomValue (H : ℝ → ℝ) := liminf (normalized H) (𝓝[>] 0)
def topValue (H : ℝ → ℝ) := limsup (normalized H) (𝓝[>] 0)

theorem range_bounds :
    IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (normalized G) ∧
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (normalized G) := by
  have h := observed_range B Q hg hs
  exact ⟨⟨0,eventually_map.mpr (h.mono fun _ hr => hr.1)⟩,
    ⟨1,eventually_map.mpr (h.mono fun _ hr => hr.2)⟩⟩

def edgeValue (H : ℝ → ℝ) (a : ℝ) := a = bottomValue H ∨ a = topValue H

theorem endpoints_live {a : ℝ} (ep : edgeValue G a) :
    MapClusterPt a (𝓝[>] 0) (normalized G) := by
  obtain ⟨l,h⟩ := range_bounds B Q hg hs
  rcases ep with rfl|rfl
  · exact MapClusterPt.liminf h.isCoboundedUnder_ge l
  · exact MapClusterPt.limsup l.isCoboundedUnder_le h

theorem endpoint_law_along {a : ℝ} (ep : edgeValue G a)
    {U : Ultrafilter ℝ} (fine : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (lim : Tendsto (normalized G) (U : Filter ℝ) (𝓝 a)) :
    ∃ μ ν : Measure ℝ,
      UV.Physical G U μ ∧ UV.Physical (Source.omitted B Q hg hs) U ν ∧
      UV.Physical S.timeRead U (μ+ν) ∧ energyRead μ 1 = a ∧
      SpectralBalance.first μ 1 = 8*a ∧
      ∀ t : ℝ, 0 < t → curve μ t ∈ Set.Icc (bottomValue G) (topValue G) := by
  obtain ⟨μ,ν,vis,miss,all⟩ := shared B Q hg hs fine
  have eq : energyRead μ 1 = a :=
    tendsto_nhds_unique ((vis.2.2.2.2 1 one_pos).congr (fun r => by
      simp only [UV.blowup,one_mul,normalized] : ∀ r, UV.blowup G 1 r = normalized G r)) lim
  have bounds (t : ℝ) (tp : 0 < t) : curve μ t ∈ Set.Icc (bottomValue G) (topValue G) := by
    obtain ⟨l,h⟩ := range_bounds B Q hg hs
    have cl := curve_cluster fine vis tp
    exact ⟨cl.liminf_le l,cl.le_limsup h⟩
  refine ⟨μ,ν,vis,miss,all,eq,?_,bounds⟩
  have one : curve μ 1 = a := by rw [curve,one_pow,one_mul,eq]
  rw [← eq]
  apply critical_first vis.2.2.1 vis.2.1
  rcases ep with bot|top
  · left
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
    exact (one.trans bot).trans_le (bounds t ht).1
  right
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with t ht
  exact (bounds t ht).2.trans_eq (one.trans top).symm

theorem endpoint_law {a : ℝ} (ep : edgeValue G a) :
    ∃ (U : Ultrafilter ℝ) (μ ν : Measure ℝ), (U : Filter ℝ) ≤ 𝓝[>] 0 ∧
      UV.Physical G U μ ∧ UV.Physical (Source.omitted B Q hg hs) U ν ∧
      UV.Physical S.timeRead U (μ+ν) ∧ energyRead μ 1 = a ∧
      SpectralBalance.first μ 1 = 8*a ∧
      ∀ t : ℝ, 0 < t → curve μ t ∈ Set.Icc (bottomValue G) (topValue G) := by
  obtain ⟨U,fine,lim⟩ := mapClusterPt_iff_ultrafilter.mp (endpoints_live B Q hg hs ep)
  obtain ⟨μ,ν,h⟩ := endpoint_law_along B Q hg hs ep fine lim
  exact ⟨U,μ,ν,fine,h⟩

#print axioms endpoint_law

def secondMoment (ρ : Measure ℝ) (t : ℝ) :=
  ∫ e, e^2 * Real.exp (-t*e) ∂ρ

theorem second_finite (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) (tp : 0 < t) :
    Integrable (fun e => e^2 * Real.exp (-t*e)) ρ := by
  have pos : ∀ᵐ e : ℝ ∂ρ, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  apply ((first_integrable cu hn (half_pos tp)).const_mul (t/2)⁻¹).mono'
    (show Continuous (fun e : ℝ => e^2 * Real.exp (-t*e)) by fun_prop).aestronglyMeasurable
  filter_upwards [pos] with e ep
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have h := (Real.mul_exp_neg_le_exp_neg_one (t/2*e)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))
  have l : e * Real.exp (-(t/2*e)) ≤ (t/2)⁻¹ := by
    rw [← one_div,le_div_iff₀ (half_pos tp),mul_comm,← mul_assoc]
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (mul_nonneg ep (Real.exp_pos _).le))
  rw [show -t*e = -(t/2*e) + -(t/2)*e by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem first_deriv (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) (tp : 0 < t) :
    HasDerivAt (SpectralBalance.first ρ) (-secondMoment ρ t) t := by
  let f := fun s e : ℝ => e*Real.exp (-s*e)
  let j := fun s e : ℝ => -(e^2*Real.exp (-s*e))
  have pos : ∀ᵐ e : ℝ ∂ρ, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  have der : HasDerivAt (fun s => ∫ e, f s e ∂ρ) (∫ e, j t e ∂ρ) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := j)
      (lt_mem_nhds (half_lt_self tp)) ?_ (first_integrable cu hn tp)
      (second_finite cu hn tp).neg.aestronglyMeasurable ?_
      (second_finite cu hn (half_pos tp)) ?_).2
    · exact Eventually.of_forall fun s => (show Continuous (f s) by unfold f; fun_prop).aestronglyMeasurable
    · filter_upwards [pos] with e he
      intro s hs'
      unfold j
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hs'.le) he)) (sq_nonneg _)
    · refine Eventually.of_forall fun e s _ => ?_
      unfold f j
      refine ((((hasDerivAt_id' s).neg.mul_const e).exp).const_mul e).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
  unfold j at der
  rw [integral_neg] at der
  exact der

theorem curvature (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (h : IsLocalExtr (curve ρ) 1) :
    deriv (deriv (curve ρ)) 1 = secondMoment ρ 1 - 72 * energyRead ρ 1 := by
  have eq : deriv (curve ρ) =ᶠ[𝓝 1]
      (fun x => x^7 * (8 * energyRead ρ x - x * SpectralBalance.first ρ x)) := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
    exact (curve_deriv cu hn hx).deriv
  have p := hasDerivAt_id' (1:ℝ)
  have der := (p.pow 7).mul (((read_deriv cu hn one_pos).const_mul 8).sub
    (p.mul (first_deriv cu hn one_pos)))
  refine eq.deriv_eq.trans (der.deriv.trans ?_)
  norm_num [critical_first cu hn h]
  ring

private theorem flat {f : ℝ → ℝ} (lo : IsLocalMin f 1) (hi : IsLocalMax f 1) :
    deriv (deriv f) 1 = 0 := by
  have same : f =ᶠ[𝓝 1] (fun _ => f 1) := by
    filter_upwards [lo,hi] with x a b
    exact le_antisymm b a
  have d : deriv f =ᶠ[𝓝 1] (fun _ => 0) := by
    filter_upwards [eventually_eventually_nhds.mpr same] with x hx
    exact (Filter.EventuallyEq.deriv_eq hx).trans (deriv_const _ _)
  exact d.deriv_eq.trans (deriv_const _ _)

#print axioms curvature

theorem at_edges_along {a : ℝ} (ep : edgeValue G a)
    {U : Ultrafilter ℝ} (fine : (U : Filter ℝ) ≤ 𝓝[>] 0)
    (lim : Tendsto (normalized G) (U : Filter ℝ) (𝓝 a)) :
    ∃ μ ν : Measure ℝ,
      UV.Physical G U μ ∧ UV.Physical (Source.omitted B Q hg hs) U ν ∧
      UV.Physical S.timeRead U (μ+ν) ∧ energyRead μ 1 = a ∧
      SpectralBalance.first μ 1 = 8*a ∧
      (a = bottomValue G → 72*a ≤ secondMoment μ 1) ∧
      (a = topValue G → secondMoment μ 1 ≤ 72*a) := by
  obtain ⟨μ,ν,vis,miss,full,eq,moment,all⟩ := endpoint_law_along B Q hg hs ep fine lim
  refine ⟨μ,ν,vis,miss,full,eq,moment,?_,?_⟩
  · intro bot
    have h : IsLocalMin (curve μ) 1 := by
      filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
      have one : curve μ 1 = bottomValue G := by rw [curve,one_pow,one_mul,eq,bot]
      exact one.trans_le (all x hx).1
    have cu := curvature vis.2.2.1 vis.2.1 (Or.inl h)
    rw [eq] at cu
    rw [← sub_nonneg,← cu]
    by_contra! neg
    have hi := isLocalMax_of_deriv_deriv_neg neg h.deriv_eq_zero
      (curve_deriv vis.2.2.1 vis.2.1 one_pos).continuousAt
    exact neg.ne (flat h hi)
  intro top
  have h : IsLocalMax (curve μ) 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
    have one : curve μ 1 = topValue G := by rw [curve,one_pow,one_mul,eq,top]
    exact (all x hx).2.trans_eq one.symm
  have cu := curvature vis.2.2.1 vis.2.1 (Or.inr h)
  rw [eq] at cu
  rw [← sub_nonpos,← cu]
  by_contra! pos
  have lo := isLocalMin_of_deriv_deriv_pos pos h.deriv_eq_zero
    (curve_deriv vis.2.2.1 vis.2.1 one_pos).continuousAt
  exact pos.ne' (flat lo h)

theorem at_edges {a : ℝ} (ep : edgeValue G a) :
    ∃ (U : Ultrafilter ℝ) (μ ν : Measure ℝ), (U : Filter ℝ) ≤ 𝓝[>] 0 ∧
      UV.Physical G U μ ∧ UV.Physical (Source.omitted B Q hg hs) U ν ∧
      UV.Physical S.timeRead U (μ+ν) ∧ energyRead μ 1 = a ∧
      SpectralBalance.first μ 1 = 8*a ∧
      (a = bottomValue G → 72*a ≤ secondMoment μ 1) ∧
      (a = topValue G → secondMoment μ 1 ≤ 72*a) := by
  obtain ⟨U,fine,lim⟩ := mapClusterPt_iff_ultrafilter.mp (endpoints_live B Q hg hs ep)
  obtain ⟨μ,ν,h⟩ := at_edges_along B Q hg hs ep fine lim
  exact ⟨U,μ,ν,fine,h⟩

def balanced (μ : Measure ℝ) : Prop :=
  SpectralBalance.first μ 1 = 8 * energyRead μ 1

def criticalOrder (H : ℝ → ℝ) : Prop :=
  ∀ μ ν : Measure ℝ, UV.LimitMeasure H μ → UV.LimitMeasure H ν →
    balanced μ → balanced ν →
    secondMoment μ 1 ≤ 72 * energyRead μ 1 →
    72 * energyRead ν 1 ≤ secondMoment ν 1 →
    energyRead μ 1 ≤ energyRead ν 1

theorem order_iff :
    criticalOrder G ↔ ∃ a, UVRead G a := by
  constructor
  · intro ord
    obtain ⟨U,μ,_,fu,hu,_,_,u,pu,_,hi⟩ := at_edges B Q hg hs (a := topValue G) (Or.inr rfl)
    obtain ⟨V,ν,_,fv,hv,_,_,v,pv,lo,_⟩ := at_edges B Q hg hs (a := bottomValue G) (Or.inl rfl)
    have le := ord μ ν ⟨U,fu,hu⟩ ⟨V,fv,hv⟩
      (by rw [balanced,u,pu]) (by rw [balanced,v,pv]) (by rw [u];exact hi rfl) (by rw [v];exact lo rfl)
    rw [u,v] at le
    obtain ⟨lower,upper⟩ := range_bounds B Q hg hs
    exact ⟨bottomValue G,tendsto_of_le_liminf_of_limsup_le le_rfl le upper lower⟩
  rintro ⟨a,lim⟩ μ ν ⟨U,fu,hu⟩ ⟨V,fv,hv⟩ _ _ _ _
  have read {W : Ultrafilter ℝ} {σ : Measure ℝ} (fine : (W : Filter ℝ) ≤ 𝓝[>] 0)
      (h : UV.Physical G W σ) : energyRead σ 1 = a :=
    tendsto_nhds_unique ((h.2.2.2.2 1 one_pos).congr
      (fun r => by simp only [UV.blowup,one_mul,normalized] :
        ∀ r, UV.blowup G 1 r = normalized G r)) (lim.mono_left fine)
  exact (read fu hu).trans_le (read fv hv).symm.le

#print axioms at_edges
#print axioms order_iff

/-- The omitted sector is antitone too, so removing it can only reduce
the positive increment of the unweighted reading. -/
theorem local_step {s u : ℝ} (up : 0 ≤ u) (sp : 0 < s) (fit : s+s*u ≤ traceRadius) :
    zoomWeight s * (G s - G (s+s*u)) ≤ 1024*u := by
  have le := le_add_of_nonneg_right (a := s) (mul_nonneg sp.le up)
  have q := sp.trans_le le
  have old := Source.clock_identity B Q hg hs sp
  have new := Source.clock_identity B Q hg hs q
  have cmp : G s - G (s+s*u) ≤ S.timeRead s - S.timeRead (s+s*u) := by
    rw [← old,← new]
    conv_rhs => rw [add_sub_add_comm,add_sub_add_comm,sub_self,add_zero]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (omitted_order B Q hg hs sp q le))
  exact (mul_le_mul_of_nonneg_left cmp
    (zoomWeight_pos sp ((le.trans fit).trans_lt radius_lt)).le).trans
      (physical_step hg hs S.pair.axial up sp fit)

theorem grid_bounds {s : ℝ} (sp : 0 < s) (small : 2*s ≤ traceRadius) :
    let r := radius ⌊s⁻¹⌋₊
    normalized G r ≤ normalized G s + 1024*(2*s) ∧
    normalized G s ≤ (1+2*s)^8 * normalized G r := by
  intro r
  have rp : 0 < r := radius_positive _
  have rs : r ≤ s := (inv_le_comm₀ (by positivity : 0 < (⌊s⁻¹⌋₊:ℝ)+1) sp).mpr
    (Nat.lt_floor_add_one _).le
  have ss : s ≤ traceRadius := (le_mul_of_one_le_left sp.le one_le_two).trans small
  have right : s ≤ r*(1+2*s) := by
    unfold r radius
    rw [le_inv_mul_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr sp).le) sp.le
    rw [inv_mul_cancel₀ sp.ne'] at e
    rw [add_mul,one_mul]
    exact add_le_add e (le_mul_of_one_le_left sp.le one_le_two)
  have fit : r+r*(2*s) ≤ traceRadius := by
    have x := (mul_le_of_le_one_right rp.le (small.trans radius_lt.le)).trans rs
    exact (add_le_add rs x).trans ((two_mul s).symm.trans_le small)
  have wp := zoomWeight_pos rp (rs.trans_lt (ss.trans_lt radius_lt))
  have nn : 0 ≤ G s := integral_nonneg fun _ => (Real.exp_pos _).le
  constructor
  · rw [mul_add,mul_one] at right
    have l := local_step B Q hg hs (by positivity : 0 ≤ 2*s) rp fit
    rw [mul_sub] at l
    refine (sub_le_iff_le_add'.mp l).trans (add_le_add_left ?_ _)
    exact (mul_le_mul_of_nonneg_left (monotone B Q hs hg sp (sp.trans_le right) right) wp.le).trans
      (mul_le_mul_of_nonneg_right (zoomWeight_mono rp rs ss) nn)
  have a := Real.log_pos (one_lt_inv_iff₀.mpr ⟨sp,ss.trans_lt radius_lt⟩)
  have b := Real.log_le_log (inv_pos.mpr sp) (inv_anti₀ rp rs)
  have ratio : zoomWeight s ≤ (1+2*s)^8 * zoomWeight r :=
    (mul_le_mul (pow_le_pow_left₀ sp.le right 8) (pow_le_pow_left₀ a.le b 2)
      (sq_nonneg _) (by positivity)).trans_eq (by unfold zoomWeight; ring)
  unfold normalized
  rw [← mul_assoc]
  exact mul_le_mul ratio (monotone B Q hs hg rp sp rs) nn
    (mul_nonneg (by positivity) wp.le)

theorem grid_cluster {a : ℝ} (h : MapClusterPt a (𝓝[>] 0) (normalized G)) :
    a ∈ marks (price S) := by
  obtain ⟨U,fine,lim⟩ := mapClusterPt_iff_ultrafilter.mp h
  let idx := fun r : ℝ => ⌊r⁻¹⌋₊
  have far : Tendsto idx (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  refine ⟨U.map idx,far.mono_left fine,?_⟩
  change Tendsto _ (Filter.map idx (U : Filter ℝ)) _
  rw [tendsto_map'_iff]
  have z : Tendsto (fun s : ℝ => s) (U : Filter ℝ) (𝓝 0) :=
    tendsto_id.mono_left (fine.trans nhdsWithin_le_nhds)
  have lo := lim.div (((z.const_mul 2).const_add 1).pow 8) (by norm_num)
  have hi := lim.add ((z.const_mul 2).const_mul 1024)
  simp only [mul_zero,add_zero,one_pow,div_one] at lo hi
  have both : ∀ᶠ s in (U : Filter ℝ), normalized G s / (1+2*s)^8 ≤ normalized G (radius (idx s)) ∧
      normalized G (radius (idx s)) ≤ normalized G s + 1024*(2*s) := by
    filter_upwards [fine (Ioc_mem_nhdsGT (half_pos radius_pos))] with s hs'
    obtain ⟨l,r⟩ := grid_bounds B Q hg hs hs'.1 ((le_div_iff₀' zero_lt_two).mp hs'.2)
    exact ⟨(div_le_iff₀' (pow_pos (add_pos one_pos (mul_pos zero_lt_two hs'.1)) 8)).mpr r,l⟩
  have sampled := tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  have rad : Tendsto (radius ∘ idx) (U : Filter ℝ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.comp (far.mono_left fine),
      Eventually.of_forall fun _ => radius_positive _⟩
  have sum := sampled.add ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
  rw [add_zero] at sum
  exact sum.congr fun s => by simp only [Function.comp_apply,price,physical_pair B Q hs hg,normalized,mul_add]

#print axioms grid_cluster

theorem closed_heights (T : Row g slope m o hm F) : IsClosed (heights T) := by
  let J := (atTop : Filter ℕ) ⊓ 𝓟 {n | clearAt T n}
  have eq : heights T = {a | ClusterPt a (Filter.map (price T) J)} := by
    ext a
    change a ∈ heights T ↔ MapClusterPt a J (price T)
    rw [mapClusterPt_iff_ultrafilter]
    constructor
    · rintro ⟨V,fine,clear,lim⟩
      exact ⟨V,le_inf fine (le_principal_iff.mpr clear),lim⟩
    rintro ⟨V,fine,lim⟩
    exact ⟨V,fine.trans inf_le_left,le_principal_iff.mp (fine.trans inf_le_right),lim⟩
  rw [eq]
  exact isClosed_setOfPred_clusterPt

theorem twice_cleared (gap : bottomValue G < topValue G) :
    Set.Icc (bottomValue G) (topValue G) ⊆ heights S := by
  rw [← closure_Ioo gap.ne]
  apply closure_minimal _ (closed_heights S)
  exact visible_interval B Q hg hs
    (grid_cluster B Q hg hs (endpoints_live B Q hg hs (Or.inl rfl)))
    (grid_cluster B Q hg hs (endpoints_live B Q hg hs (Or.inr rfl)))

def clearedLaw (μ : Measure ℝ) : Prop :=
  ∃ (V : Ultrafilter ℕ) (ν : Measure ℝ), (V : Filter ℕ) ≤ atTop ∧
    (∀ᶠ n in (V : Filter ℕ), clearAt S n) ∧
    UV.Physical G (V.map radius) μ ∧ UV.Physical (Source.omitted B Q hg hs) (V.map radius) ν ∧
    UV.Physical S.timeRead (V.map radius) (μ+ν)

theorem critical_pair (gap : bottomValue G < topValue G) {a : ℝ} (ep : edgeValue G a) :
    ∃ μ : Measure ℝ, clearedLaw B Q hg hs μ ∧ energyRead μ 1 = a ∧ balanced μ ∧
      (a = bottomValue G → 72*a ≤ secondMoment μ 1) ∧
      (a = topValue G → secondMoment μ 1 ≤ 72*a) := by
  have inside : a ∈ Set.Icc (bottomValue G) (topValue G) := by
    rcases ep with rfl|rfl
    · exact ⟨le_rfl,gap.le⟩
    exact ⟨gap.le,le_rfl⟩
  obtain ⟨V,fine,clear,lim⟩ := twice_cleared B Q hg hs gap inside
  have rad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  have vis : Tendsto (normalized G) (V.map radius : Filter ℝ) (𝓝 a) := by
    change Tendsto _ (Filter.map radius (V : Filter ℕ)) _
    rw [tendsto_map'_iff]
    have diff := lim.sub ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
    rw [sub_zero] at diff
    exact diff.congr fun n => by
      simp only [price,physical_pair B Q hs hg,mul_add,Function.comp_apply,normalized,add_sub_cancel_right]
  obtain ⟨μ,ν,obs,miss,full,eq,mom,ineq⟩ :=
    at_edges_along B Q hg hs ep (U := V.map radius) rad vis
  exact ⟨μ,⟨V,ν,fine,clear,obs,miss,full⟩,eq,by rw [balanced,eq,mom],ineq⟩

#print axioms critical_pair

section Moments
variable {X : Type*} {l : Filter X} {h : X → ℝ → ℝ} {f : ℝ → ℝ} {v : X → ℝ} {a : ℝ}

private theorem slope_limit (conv : ∀ i, ConvexOn ℝ (Set.Ioi 0) (h i))
    (lim : ∀ s : ℝ, 0 < s → Tendsto (fun i => h i s) l (𝓝 (f s)))
    (tp : 0 < t) (der : ∀ i, HasDerivAt (h i) (v i) t) (df : HasDerivAt f a t) :
    Tendsto v l (𝓝 a) := by
  have sec (s : ℝ) (sp : 0 < s) :
      Tendsto (fun i => _root_.slope (h i) t s) l (𝓝 (_root_.slope f t s)) := by
    simp only [slope_def_field]
    exact ((lim s sp).sub (lim t tp)).div_const _
  obtain ⟨left,right⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp df
  apply tendsto_order.mpr
  constructor
  · intro b ba
    obtain ⟨s,st,sp,big⟩ := ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
      (((eventually_gt_nhds tp).filter_mono nhdsWithin_le_nhds).and
        (left.eventually (lt_mem_nhds ba)))).exists
    filter_upwards [(sec s sp).eventually (lt_mem_nhds big)] with i hi
    rw [slope_comm] at hi
    exact hi.trans_le ((conv i).slope_le_of_hasDerivAt sp tp st (der i))
  intro b ab
  obtain ⟨s,ts,small⟩ := ((show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and
    (right.eventually (gt_mem_nhds ab))).exists
  filter_upwards [(sec s (tp.trans ts)).eventually (gt_mem_nhds small)] with i hi
  exact ((conv i).le_slope_of_hasDerivAt tp (tp.trans ts) ts (der i)).trans_lt hi

theorem weighted_convex (w : ℝ → ℝ) (pos : ∀ᵐ e ∂ρ, 0 ≤ w e)
    (ok : ∀ s : ℝ, 0 < s → Integrable (fun e => w e * Real.exp (-s * e)) ρ) :
    ConvexOn ℝ (Set.Ioi 0) (fun s => ∫ e, w e * Real.exp (-s*e) ∂ρ) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ap bp sum
  have inside := (convex_Ioi (0:ℝ)) hx hy ap bp sum
  simp only [smul_eq_mul] at inside ⊢
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((ok x hx).const_mul a) ((ok y hy).const_mul b)]
  apply integral_mono_ae (ok _ inside) (((ok x hx).const_mul a).add ((ok y hy).const_mul b))
  filter_upwards [pos] with e he
  have p := convexOn_exp.2 (Set.mem_univ (-x*e)) (Set.mem_univ (-y*e)) ap bp sum
  simp only [smul_eq_mul] at p
  rw [show -(a*x+b*y)*e = a*(-x*e)+b*(-y*e) by ring]
  exact (mul_le_mul_of_nonneg_left p he).trans_eq (by simp only [Pi.add_apply]; ring)

theorem read_convex (cu : HasEnergyCutoffs ρ) : ConvexOn ℝ (Set.Ioi 0) (energyRead ρ) := by
  change ConvexOn ℝ (Set.Ioi 0) (fun s => ∫ e, Real.exp (-s*e) ∂ρ)
  simpa only [one_mul,energyRead] using weighted_convex (ρ := ρ) (fun _ => 1)
    (Eventually.of_forall fun _ => zero_le_one) (fun s sp => by
      simp only [one_mul]; exact energyRead_integrable cu sp)

theorem first_convex (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) :
    ConvexOn ℝ (Set.Ioi 0) (SpectralBalance.first ρ) := by
  have pos : ∀ᵐ e : ℝ ∂ρ, 0 ≤ e := by
    rw [ae_iff,show {e : ℝ | ¬ 0 ≤ e} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  exact weighted_convex (fun e => e) pos (fun s sp => first_integrable cu hn sp)

theorem moment_transfer {μ : Measure ℝ} {U : Ultrafilter ℝ}
    (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0)
    (fine : (U : Filter ℝ) ≤ 𝓝[>] 0) (vis : UV.Physical (energyRead ρ) U μ) (tp : 0 < t) :
    Tendsto (fun r => SpectralBalance.first (window ρ r) t) (U : Filter ℝ)
      (𝓝 (SpectralBalance.first μ t)) ∧
    Tendsto (fun r => secondMoment (window ρ r) t) (U : Filter ℝ) (𝓝 (secondMoment μ t)) := by
  have lim (s : ℝ) (sp : 0 < s) :
      Tendsto (fun r => energyRead (window ρ r) s) (U : Filter ℝ) (𝓝 (energyRead μ s)) := by
    refine (vis.2.2.2.2 s sp).congr' ?_
    filter_upwards [fine self_mem_nhdsWithin] with r rp
    exact (window_read rp s).symm
  have one (s : ℝ) (sp : 0 < s) :
      Tendsto (fun r => SpectralBalance.first (window ρ r) s) (U : Filter ℝ)
        (𝓝 (SpectralBalance.first μ s)) := by
    have h := slope_limit (fun r => read_convex (window_cut cu r)) lim sp
      (fun r => read_deriv (window_cut cu r) (window_zero hn r) sp)
      (read_deriv vis.2.2.1 vis.2.1 sp)
    simpa only [neg_neg] using h.neg
  have two := slope_limit (fun r => first_convex (window_cut cu r) (window_zero hn r)) one tp
    (fun r => first_deriv (window_cut cu r) (window_zero hn r) tp)
    (first_deriv vis.2.2.1 vis.2.1 tp)
  exact ⟨one t tp,by simpa only [neg_neg] using two.neg⟩
end Moments

#print axioms moment_transfer

/-- The two readings are the constant and energy on the same tilted law. -/
def momentGram (ρ : Measure ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![energyRead ρ 1, SpectralBalance.first ρ 1;
     SpectralBalance.first ρ 1, secondMoment ρ 1]

theorem det_at_balance (h : balanced ρ) :
    (momentGram ρ).det = energyRead ρ 1 * (secondMoment ρ 1 - 64 * energyRead ρ 1) := by
  rw [momentGram,Matrix.det_fin_two_of,show SpectralBalance.first ρ 1 = _ from h]
  ring

theorem momentGram_nonneg (cu : HasEnergyCutoffs ρ) (hn : ρ (Set.Iio 0) = 0) :
    0 ≤ (momentGram ρ).det := by
  by_cases z : ρ = 0
  · simp [z,momentGram,Matrix.det_fin_two,energyRead,SpectralBalance.first,secondMoment]
  let m := SpectralBalance.mean ρ 1
  have a := energyRead_integrable cu (one_pos : (0:ℝ)<1)
  have b := first_integrable cu hn (one_pos : (0:ℝ)<1)
  have c := second_finite cu hn (one_pos : (0:ℝ)<1)
  have h : 0 ≤ ∫ e, (e^2 * Real.exp (-1*e) - (2*m)*(e*Real.exp (-1*e))) +
      m^2 * Real.exp (-1*e) ∂ρ := by
    apply integral_nonneg
    intro e
    exact (mul_nonneg (sq_nonneg (e-m)) (Real.exp_pos (-1*e)).le).trans_eq (by ring)
  rw [integral_add (c.sub' (b.const_mul _)) (a.const_mul _),integral_sub c (b.const_mul _),
    integral_const_mul,integral_const_mul] at h
  change 0 ≤ secondMoment ρ 1 - 2*m * SpectralBalance.first ρ 1 + m^2 * energyRead ρ 1 at h
  have p := read_pos cu z (one_pos : (0:ℝ)<1)
  rw [momentGram,Matrix.det_fin_two_of]
  refine (mul_nonneg p.le h).trans_eq ?_
  unfold m SpectralBalance.mean
  field_simp
  ring

def nativeGram (ρ : Measure ℝ) (n : ℕ) := momentGram (window ρ (radius n))

theorem transfer_at {μ : Measure ℝ} {V : Ultrafilter ℕ} (fine : (V : Filter ℕ) ≤ atTop)
    (vis : UV.Physical G (V.map radius) μ) :
    Tendsto (price S) (V : Filter ℕ) (𝓝 (energyRead μ 1)) ∧
    Tendsto (nativeGram (visible B Q hg hs)) (V : Filter ℕ) (𝓝 (momentGram μ)) := by
  have rad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  have sub := visible_le B Q hg hs
  have cu : HasEnergyCutoffs (visible B Q hg hs) := fun t ht =>
    (lintegral_mono' sub le_rfl).trans_lt (B.E.cut t ht)
  have hn : visible B Q hg hs (Set.Iio 0) = 0 := le_antisymm ((sub _).trans_eq B.E.hn) bot_le
  obtain ⟨l,r⟩ := moment_transfer cu hn (U := V.map radius) rad vis one_pos
  have unit := vis.2.2.2.2 1 one_pos
  change Tendsto _ (Filter.map radius (V : Filter ℕ)) _ at unit l r
  rw [tendsto_map'_iff] at unit l r
  constructor
  · have eq := unit.add ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
    rw [add_zero] at eq
    exact eq.congr fun n => by
      simp only [Function.comp_apply,UV.blowup,one_mul,price,physical_pair B Q hs hg,mul_add]
  have entry : Tendsto (fun n => energyRead (window (visible B Q hg hs) (radius n)) 1)
      (V : Filter ℕ) (𝓝 (energyRead μ 1)) :=
    unit.congr fun n => (window_read (radius_positive n) 1).symm
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro k
  fin_cases j <;> fin_cases k
  · exact entry
  · exact l
  · exact l
  · exact r

theorem native_transfer {μ : Measure ℝ} (h : clearedLaw B Q hg hs μ) :
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
      (∀ᶠ n in (V : Filter ℕ), clearAt S n) ∧
      Tendsto (price S) (V : Filter ℕ) (𝓝 (energyRead μ 1)) ∧
      Tendsto (nativeGram (visible B Q hg hs)) (V : Filter ℕ) (𝓝 (momentGram μ)) := by
  obtain ⟨V,ν,fine,clear,vis,_⟩ := h
  refine ⟨V,fine,clear,transfer_at B Q hg hs fine vis⟩

#print axioms momentGram_nonneg
#print axioms native_transfer

/-- A limiting matrix on cleared cuts, with its actual observed price. -/
def clearedMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
    (∀ᶠ n in (V : Filter ℕ), clearAt S n) ∧
    Tendsto (price S) (V : Filter ℕ) (𝓝 (M 0 0)) ∧
    Tendsto (nativeGram (visible B Q hg hs)) (V : Filter ℕ) (𝓝 M)

theorem matrix_edges (gap : bottomValue G < topValue G) {a : ℝ} (ep : edgeValue G a) :
    ∃ M, clearedMatrix B Q hg hs M ∧ M 0 0 = a ∧ M 1 0 = 8*a ∧ 0 ≤ M.det ∧
      (a = bottomValue G → 8*a^2 ≤ M.det) ∧
      (a = topValue G → M.det ≤ 8*a^2) := by
  obtain ⟨μ,h,eq,bal,lo,hi⟩ := critical_pair B Q hg hs gap ep
  obtain ⟨V,fine,clear,lim,mat⟩ := native_transfer B Q hg hs h
  obtain ⟨_,_,_,_,vis,_⟩ := h
  have nn : 0 ≤ a := eq ▸ (show 0 ≤ energyRead μ 1 from
    integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨momentGram μ,⟨V,fine,clear,lim,mat⟩,eq,bal.trans (congrArg (8*·) eq),
    momentGram_nonneg vis.2.2.1 vis.2.1,?_,?_⟩
  · intro bot
    rw [det_at_balance bal,eq]
    exact (show 8*a^2 = a*(72*a-64*a) by ring).trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub (lo bot) le_rfl) nn)
  intro top
  rw [det_at_balance bal,eq]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (hi top) (le_refl (64*a))) nn).trans_eq (by ring)

def separatesEdges : Prop :=
  ∀ M N, clearedMatrix B Q hg hs M → clearedMatrix B Q hg hs N →
    M 1 0 = 8 * M 0 0 → N 1 0 = 8 * N 0 0 →
    M.det ≤ 8 * (M 0 0)^2 → 8 * (N 0 0)^2 ≤ N.det → M 0 0 ≤ N 0 0

theorem matrix_order :
    separatesEdges B Q hg hs ↔ ∃ a, Tendsto (price S) atTop (𝓝 a) := by
  constructor
  · intro order
    have le : topValue G ≤ bottomValue G := by
      by_contra! gap
      obtain ⟨M,u,a,p,_,_,hi⟩ := matrix_edges B Q hg hs gap (a := topValue G) (Or.inr rfl)
      obtain ⟨N,v,b,q,_,lo,_⟩ := matrix_edges B Q hg hs gap (a := bottomValue G) (Or.inl rfl)
      exact gap.not_ge (a.symm.trans_le ((order M N u v (by rw [a,p]) (by rw [b,q])
        (by rw [a]; exact hi rfl) (by rw [b]; exact lo rfl)).trans_eq b))
    obtain ⟨l,u⟩ := range_bounds B Q hg hs
    exact ⟨bottomValue G,(direct B Q hs hg).mpr
      (tendsto_of_le_liminf_of_limsup_le le_rfl le u l)⟩
  rintro ⟨a,lim⟩ M N ⟨_,u,_,x,_⟩ ⟨_,v,_,y,_⟩ _ _ _ _
  exact (tendsto_nhds_unique x (lim.mono_left u)).trans_le
    (tendsto_nhds_unique (lim.mono_left v) y).le

#print axioms matrix_edges
#print axioms matrix_order

def standardGram (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,8*a;8*a,72*a]

theorem standard_det (a : ℝ) : (standardGram a).det = 8*a^2 := by
  rw [standardGram,Matrix.det_fin_two_of]
  ring

theorem fixed_gram {a : ℝ} (lim : Tendsto (price S) atTop (𝓝 a)) :
    Tendsto (nativeGram (visible B Q hg hs)) atTop (𝓝 (standardGram a)) := by
  have uv := (direct B Q hs hg).mp lim
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro V fine
  have rad : Tendsto radius (V : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.mono_left fine,Eventually.of_forall radius_positive⟩
  obtain ⟨μ,_,vis,_⟩ := shared B Q hg hs (U := V.map radius) rad
  have h := transfer_at B Q hg hs fine vis
  have eq := tendsto_nhds_unique h.1 (lim.mono_left fine)
  have flatness : ∀ᶠ x in 𝓝 (1:ℝ), curve μ x = curve μ 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x xp
    have r := tendsto_nhds_unique (vis.2.2.2.2 x xp) ((uv_dilate uv xp).mono_left
      (show (V.map radius : Filter ℝ) ≤ 𝓝[>] 0 from rad))
    rw [curve,curve,eq,r,one_pow,one_mul,mul_div_cancel₀ _ (pow_pos xp 8).ne']
  have low : IsLocalMin (curve μ) 1 := flatness.mono fun _ h => h.ge
  have high : IsLocalMax (curve μ) 1 := flatness.mono fun _ h => h.le
  have f := critical_first vis.2.2.1 vis.2.1 (Or.inl low)
  have c := curvature vis.2.2.1 vis.2.1 (Or.inl low)
  rw [flat low high,eq,eq_comm,sub_eq_zero] at c
  have same : momentGram μ = standardGram a := by rw [momentGram,f,c,eq,standardGram]
  exact same ▸ h.2

#print axioms fixed_gram

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent
