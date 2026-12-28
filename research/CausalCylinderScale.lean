import research.CausalCylinderLedger

/-! Wilson mass on the positive side of the actual moving crossing. -/
namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  {s : Set ℝ}

open UV.Recut UV.Recut.SpectralBalance Waiting


theorem reciprocal_cap {r : ℝ} (rp : 0 < r) (small : r ≤ 1) :
    r * entryEnergy r ≤ 24 := by
  let j := ⌈r⁻¹⌉₊
  have h : targetMean j ≤ 8 := sub_le_self _ (mul_nonneg two_pos.le
    (inv_nonneg.mpr (Real.log_nonneg (by rw [radius,inv_inv]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)))))
  have k : (j:ℝ)+1 ≤ r⁻¹ + 1 + 1 :=
    add_le_add (Nat.ceil_lt_add_one (inv_pos.mpr rp).le).le le_rfl
  rw [entryEnergy,threshold,radius,div_inv_eq_mul,← mul_assoc,mul_right_comm]
  have u := mul_le_mul_of_nonneg_left k rp.le
  rw [mul_add r (r⁻¹+1),mul_add r (r⁻¹),mul_inv_cancel₀ rp.ne',mul_one] at u
  calc
    _ ≤ (r * ((j:ℝ)+1))*8 := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (1+1+1:ℝ)*8 := mul_le_mul_of_nonneg_right
      (u.trans (add_le_add (add_le_add le_rfl small) small)) (by norm_num)
    _ ≤ _ := by norm_num

theorem compare_high {μ : Measure ℝ} (cut : HasEnergyCutoffs μ)
    (hn : μ (Set.Iio 0) = 0) {x c : ℝ} (xp : 0 < x) (cp : 0 < c) (R d : ℝ) :
    highRead μ d x ≤ Real.exp (c*(2*R)) * highRead μ d (c*x) +
      Real.exp (-R) * energyRead μ ((1/2)*x) := by
  have hp := mul_pos (half_pos (one_pos : (0:ℝ)<1)) xp
  have a := ((energyRead_integrable cut (mul_pos cp xp)).const_mul (Real.exp (c*(2*R))))
  have b := (energyRead_integrable cut hp).const_mul (Real.exp (-R))
  unfold highRead energyRead
  rw [← integral_const_mul,← integral_const_mul]
  refine le_trans ?_ (add_le_add le_rfl (setIntegral_le_integral (s := Set.Ioi d) b
    (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))
  rw [← integral_add a.integrableOn b.integrableOn]
  apply integral_mono_ae (energyRead_integrable cut xp).integrableOn
    (a.integrableOn.add b.integrableOn)
  have pos : ∀ᵐ E : ℝ ∂μ, 0 ≤ E := by
    rw [ae_iff,show {E : ℝ | ¬ 0 ≤ E} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  filter_upwards [ae_restrict_of_ae pos] with E e
  rcases le_total (x*E) (2*R) with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    dsimp only
    rw [← Real.exp_add,Real.exp_le_exp,neg_mul,neg_mul,mul_assoc c x,← sub_eq_add_neg,← mul_sub]
    exact (neg_nonpos.mpr (mul_nonneg xp.le e)).trans (mul_nonneg cp.le (sub_nonneg.mpr h))
  · refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    dsimp only
    rw [← Real.exp_add,Real.exp_le_exp,neg_mul,neg_mul,← neg_add,neg_le_neg_iff]
    calc
      _ ≤ x*E/2 + (1/2*x)*E := add_le_add (by rw [le_div_iff₀ two_pos,mul_comm R]; exact h) le_rfl
      _ = _ := by ring


def upperSample (μ : Measure ℝ) (r : ℝ) := highRead μ (entryEnergy r) r

theorem scale_comparison (S : Row g slope m o hm F) {x c : ℝ}
    (xp : 0 < x) (cp : 0 < c) (fit : c*x ≤ 1) (R : ℝ) :
    S.timeRead x ≤ Real.exp 24 * S.timeRead (c*x) +
      Real.exp (c*(2*R)) * upperSample S.spectrum (c*x) +
      Real.exp (-R) * S.timeRead ((1/2)*x) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have h := mul_pos cp xp
  rw [read _ xp,read _ h,read _ (mul_pos (half_pos one_pos) xp),
    ← split_read cut (entryEnergy (c*x)) xp,add_assoc]
  refine add_le_add ((low_read_price cut hn h xp _).trans ?_) (compare_high cut hn xp cp R _)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (reciprocal_cap h fit))
    (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem upper_zero (S : Row g slope m o hm F) (hg : g.IsSimple) (hs : 0 < slope)
    (empty : UVRead (upperSample S.spectrum) 0) : UVRead S.timeRead 0 := by
  have shape := UV.trace_shape hg hs S.pair.axial S.pair.spectral
  have hp := half_pos (one_pos : (0:ℝ) < 1)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have tiny : Tendsto (fun t : ℝ => Real.exp 24 * (1/t^8)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun t : ℝ => 1/t^8) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0))).const_mul (Real.exp 24)
  obtain ⟨c,cp,cb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (tiny.eventually (gt_mem_nhds (half_pos ep)))).exists
  have tail : Tendsto (fun R : ℝ => Real.exp (-R) * (1/(1/2:ℝ)^8)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (1/(1/2:ℝ)^8)
  obtain ⟨R,rb⟩ := (tail.eventually (gt_mem_nhds (half_pos ep))).exists
  have mid := uv_dilate empty cp
  rw [zero_div,UVRead] at mid
  have lim := (((UV.zoom_ratio cp).const_mul (Real.exp 24)).add
      (mid.const_mul (Real.exp (c*(2*R))))).add ((UV.zoom_ratio hp).const_mul (Real.exp (-R)))
  rw [mul_zero,add_zero] at lim
  have good := add_lt_add cb rb
  rw [add_halves] at good
  filter_upwards [Ioc_mem_nhdsGT (div_pos one_pos cp),UV.physical_bounds shape cp,
    UV.physical_bounds shape hp,lim.eventually (gt_mem_nhds good)] with x hx h1 h2 small
  have nn : 0 ≤ zoomWeight x := mul_nonneg (pow_nonneg hx.1.le _) (sq_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg nn (limit_order S.pair.axial hs hx.1 le_rfl).1)]
  have h := mul_le_mul_of_nonneg_left (scale_comparison S hx.1 cp
    (by rw [mul_comm]; exact (le_div_iff₀ cp).mp hx.2) R) nn
  rw [mul_add,mul_add,mul_left_comm (zoomWeight x) (Real.exp 24),
    mul_left_comm (zoomWeight x) (Real.exp (c*(2*R))),mul_left_comm (zoomWeight x) (Real.exp (-R))] at h
  exact h.trans_lt ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h1.2 (Real.exp_pos _).le) le_rfl)
    (mul_le_mul_of_nonneg_left h2.2 (Real.exp_pos _).le)).trans_lt small)


def gridHigh (μ : Measure ℝ) (i : ℕ) :=
  zoomWeight (radius i) * highRead μ (threshold (i+1)) (radius i)

theorem grid_zero (S : Row g slope m o hm F) (h : Tendsto (gridHigh S.spectrum) atTop (𝓝 0)) :
    UVRead (upperSample S.spectrum) 0 := by
  obtain ⟨cut,hn,_,_,_,_⟩ := S.pair.spectral
  let idx (r : ℝ) := ⌈r⁻¹⌉₊ - 1
  have deep : Tendsto idx (𝓝[>] (0:ℝ)) atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually
      (eventually_ge_atTop ((n:ℝ)+1))] with r hr
    have e : n+1 ≤ ⌈r⁻¹⌉₊ := by
      rw [← Nat.cast_le (α := ℝ),Nat.cast_succ]
      exact hr.trans (Nat.le_ceil _)
    exact Nat.le_sub_one_of_lt e
  have lim := (h.comp deep).const_mul ((2:ℝ)^8)
  rw [mul_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (mul_nonneg (pow_nonneg (show 0 < r from hr).le _) (sq_nonneg _))
      (integral_nonneg fun _ => (Real.exp_pos _).le)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with r hr
  have p := hr.1
  have ep : idx r + 1 = ⌈r⁻¹⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr (inv_pos.mpr p))
  have sp := radius_positive (idx r)
  have sr : radius (idx r) ≤ r := by
    rw [radius,← Nat.cast_succ,Nat.succ_eq_add_one,ep]
    exact (inv_anti₀ (inv_pos.mpr p) (Nat.le_ceil r⁻¹)).trans_eq (inv_inv r)
  have rs : r ≤ 2 * radius (idx r) := by
    rw [radius,← Nat.cast_succ,Nat.succ_eq_add_one,ep,← div_eq_mul_inv,le_div_iff₀
      ((inv_pos.mpr p).trans_le (Nat.le_ceil _))]
    have u := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (inv_pos.mpr p).le).le p.le
    rw [mul_add,mul_inv_cancel₀ p.ne',mul_one] at u
    exact u.trans ((add_le_add le_rfl hr.2).trans_eq (one_add_one_eq_two))
  have z : zoomWeight r ≤ 2^8 * zoomWeight (radius (idx r)) := by
    rw [zoomWeight,zoomWeight,← mul_assoc,← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ p.le rs 8)
      (pow_le_pow_left₀ (Real.log_nonneg (one_le_inv₀ p |>.mpr hr.2))
        (Real.log_le_log (inv_pos.mpr p) (inv_anti₀ sp sr)) 2)
      (sq_nonneg _) (by positivity)
  dsimp only [Function.comp_apply,gridHigh,upperSample,entryEnergy]
  rw [ep,← mul_assoc]
  refine mul_le_mul z ?_ (integral_nonneg fun _ => (Real.exp_pos _).le)
    (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg sp.le _) (sq_nonneg _)))
  apply integral_mono_ae (energyRead_integrable cut p).integrableOn
    (energyRead_integrable cut sp).integrableOn
  have pos : ∀ᵐ E : ℝ ∂S.spectrum, 0 ≤ E := by
    rw [ae_iff,show {E : ℝ | ¬ 0 ≤ E} = Set.Iio 0 from Set.ext fun _ => not_le]
    exact hn
  filter_upwards [ae_restrict_of_ae pos] with E e
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg sr) e)


theorem grid_iff (S : Row g slope m o hm F) (hg : g.IsSimple) (hs : 0 < slope) :
    Tendsto (gridHigh S.spectrum) atTop (𝓝 0) ↔ UVRead S.timeRead 0 := by
  refine ⟨fun h => upper_zero S hg hs (grid_zero S h),fun h => ?_⟩
  obtain ⟨cut,_,_,_,read,_⟩ := S.pair.spectral
  have lim := h.comp (show Tendsto radius atTop (𝓝[>] (0:ℝ)) from
    tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩)
  have nn (i : ℕ) : 0 ≤ zoomWeight (radius i) :=
    mul_nonneg (pow_nonneg (radius_positive i).le _) (sq_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun i => mul_nonneg (nn i) (integral_nonneg fun _ => (Real.exp_pos _).le)) fun i => ?_
  dsimp only [Function.comp_apply,gridHigh]
  rw [read _ (radius_positive i)]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (energyRead_integrable cut (radius_positive _))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)) (nn i)

open Foundations.Substitutions.Model Foundations.Substitutions.YangMills
variable {n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (P : CompletePacket (Fin n) V ℝ) (Q : Translation B)

def releasedHigh (a : ℕ → Γ) (j : ℕ → P.NC) (i : ℕ) :=
  zoomWeight (radius i) * exitResponse B P Q (a i)
    {E | 0 < rayChange (threshold (i+1)) i E} i (j i) (radius i)

theorem releasedHigh_exact (hs : 0 < slope) (a : ℕ → Γ) (j : ℕ → P.NC) (i : ℕ) :
    releasedHigh B P Q a j i =
      (1 - P.ncKernel.survival () i (j i))^2 * gridHigh S.spectrum i := by
  have e : {E | 0 < rayChange (threshold (i+1)) i E} = Set.Ioi (threshold (i+1)) :=
    Set.ext fun _ => positive_ray _ _ _
  rw [releasedHigh,e,exit_read,bandRead,dif_pos (radius_positive _),
    band_weight B hs measurableSet_Ioi _ (radius_positive i),mul_left_comm]
  rfl

theorem absolute_signal [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (hg : g.IsSimple) (hs : 0 < slope) (a : ℕ → Γ) (j : ℕ → P.NC) :
    Tendsto (releasedHigh B P Q a j) atTop (𝓝 0) ↔ UVRead S.timeRead 0 := by
  rw [← grid_iff S hg hs]
  have pay := moving_release P gap j
  constructor
  · intro h
    have lim := h.div pay one_ne_zero
    rw [zero_div] at lim
    apply lim.congr'
    filter_upwards [pay.eventually (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with i nz
    rw [Pi.div_apply,releasedHigh_exact B P Q hs, mul_div_cancel_left₀ _ (ne_of_gt nz)]
  · intro h
    have lim := pay.mul h
    rw [one_mul] at lim
    exact lim.congr fun i => (releasedHigh_exact B P Q hs a j i).symm


theorem released_payment [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (hg : g.IsSimple) (hs : 0 < slope) (a : ℕ → Γ) (j : ℕ → P.NC)
    {i : ℕ} (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (ATG.price K.law i)) ↔
      ¬ Tendsto (releasedHigh B P Q a j) atTop (𝓝 0) ∧
        Summable (Survivor.waitingBefore K.law i) := by
  rw [absolute_signal B P Q gap hg hs,ATG.raw_payment K hg hs fit]

theorem release_alternative [Nonempty P.NC] (gap : 0 < PisotMassGap.massGap P)
    (hg : g.IsSimple) (hs : 0 < slope) {i : ℕ} (fit : radius i ≤ traceRadius) :
    (∀ (a : ℕ → Γ) (j : ℕ → P.NC), Tendsto (releasedHigh B P Q a j) atTop (𝓝 0)) ∨
    ¬ Summable (Survivor.waitingBefore K.law i) ∨
    ∃! b : ℝ, 0 < b ∧ Tendsto (diagonal K.law) atTop (𝓝 b) ∧
      (∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b)) ∧
      ∀ j : ℕ → P.NC, Tendsto (fun k =>
        (1 - P.ncKernel.survival () k (j k))^2 * diagonal K.law k) atTop (𝓝 b) := by
  by_cases empty : UVRead S.timeRead 0
  · exact Or.inl fun a j => (absolute_signal B P Q gap hg hs a j).mpr empty
  by_cases delays : Summable (Survivor.waitingBefore K.law i)
  · have paid := (ATG.raw_payment K hg hs fit).mpr ⟨empty,delays⟩
    obtain ⟨bound,fin⟩ := (ATG.grid_iff K hs fit).mp paid
    obtain ⟨b,law,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
    have bp := lo.trans_le hi
    have diag := (diagonal_law K hg hs b).mpr law
    exact Or.inr (Or.inr ⟨b,⟨bp,diag,record_calibration K hg hs bp diag,
      fun j => (release_law P K gap hg hs j b).mpr law⟩,
      fun _ other => tendsto_nhds_unique other.2.1 diag⟩)
  exact Or.inr (Or.inl delays)


open PisotSpec PisotSpec.Subst PisotSpec.SourceMassBudget.Native
variable {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {L : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ L) (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (tr : σ.IsTrapSet β ℓ L)
local notation "Closed" => packet σ β ℓ ex.le len L tr.closed

def observerNode : (Closed).NC :=
  ⟨⟨R.root,Finset.mem_filter.mpr ⟨R.mem,tr.overlap _ R.mem⟩⟩,
    (packet_coin σ β ℓ ex.le len L tr.closed _).mpr (tr.noncoin _ R.mem)⟩

include R in
theorem native_gap_zero :
    letI : Nonempty (Closed).NC := ⟨observerNode R len ex tr⟩
    PisotMassGap.massGap (Closed) = 0 := by
  let : Nonempty (Closed).NC := ⟨observerNode R len ex tr⟩
  apply (Closed).native_mass_zero_iff.mpr
  apply Or.inl
  apply (Closed).closed_nc_iff_not_all_reach.mpr
  intro access
  have blocked (i : (Closed).NC) : ¬ (Closed).ReachesCoincidence i := by
    intro path
    induction path with
    | exit u e member coin =>
      let z := (Closed).target u.val e.1
      have mem : z.val ∈ L := (Finset.mem_filter.mp z.property).1
      have no := (packet_coin σ β ℓ ex.le len L tr.closed z).mpr (tr.noncoin _ mem)
      exact Bool.false_ne_true (no.symm.trans coin)
    | step _ _ _ _ _ _ ih => exact ih
  exact blocked _ (access (observerNode R len ex tr))

theorem native_signal_zero (a : ℕ → Γ) (j : ℕ → (Closed).NC) :
    releasedHigh B (Closed) Q a j = 0 := by
  funext i
  rw [releasedHigh,trap_response B Q len ex tr,mul_zero]
  rfl


open JointSpectral JointSpectral.Observer Foundations.Substitutions.YangMills.Spectral

theorem same_observer (v : Thread) (k : ℕ) (t : ℤ)
    (frame : Ravel.LevelCarrier.Geometry.Occurrences (returnGeometry R len ex tr) k
      (startingVertex R len ex tr) → Motion)
    (loc : Ravel.LevelCarrier.Geometry.Occurrences (returnGeometry R len ex tr) k
      (startingVertex R len ex tr) → Γ)
    (time : Ravel.LevelCarrier.Geometry.Occurrences (returnGeometry R len ex tr) k
      (startingVertex R len ex tr) → ℝ)
    (x : CrossTime.sectorSpace B) (j : (Closed).NC) :
    clockFourth R len ex tr v k t = ovLen ℓ R.root ∧ 0 < ovLen ℓ R.root ∧
    observerEnergy B R len ex tr v k t Q frame loc time x = ‖x‖^2 ∧
    localExit B R len ex tr v k t (Closed) Q frame loc time j x = 0 := by
  refine ⟨clockFourth_exact R len ex tr v k t,ovLen_pos len.1 (tr.overlap _ R.mem),
    observer_isometry B R len ex tr v k t Q frame loc time x,?_⟩
  rw [localExit,observer_isometry,trap_fixed B Q len ex tr x k,sub_self,norm_zero,
    zero_pow (by decide : (2:ℕ) ≠ 0)]

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.upper_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.grid_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.grid_iff
#print axioms NativePisotInterface.Singular.Past.Wilson.releasedHigh_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.absolute_signal
#print axioms NativePisotInterface.Singular.Past.Wilson.released_payment
#print axioms NativePisotInterface.Singular.Past.Wilson.release_alternative
#print axioms NativePisotInterface.Singular.Past.Wilson.native_gap_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.native_signal_zero
#print axioms NativePisotInterface.Singular.Past.Wilson.same_observer
