import research.CausalCylinderSingularEnergy
import research.CausalCylinderMarks
import research.CausalCylinderSharedRows
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent.Rigidity
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open UV.Recut UV.Recut.SpectralBalance
open scoped Classical
noncomputable section

variable {μ : Measure ℝ} {s t x y u v : ℝ}

/-- On each side of the energy maximum the curve pays for its own value
by increasing this quantity. A doubling step can visit the middle region once. -/
def capacity (z y : ℝ) := if z ≤ 6 then y else if 9 ≤ z then 5 - 2*y else 2

theorem capacity_bounds (z : ℝ) (h : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ capacity z y ∧ capacity z y ≤ 5 := by
  unfold capacity
  split
  · exact ⟨h.1,h.2.trans (by norm_num)⟩
  split
  · exact ⟨sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h.2 zero_le_two).trans (by norm_num)),
      sub_le_self _ (mul_nonneg zero_le_two h.1)⟩
  norm_num

theorem capacity_step (a : x ∈ Set.Icc (0:ℝ) 1) (b : y ∈ Set.Icc (0:ℝ) 1)
    (step : 2*u ≤ v) (low : v ≤ 6 → 2*x ≤ y) (high : 9 ≤ u → 2*y ≤ x) :
    capacity u x + x ≤ capacity v y := by
  unfold capacity
  by_cases small : v ≤ 6
  · have early : u ≤ 6 := by linear_combination step/2 + small/2
    rw [if_pos early,if_pos small,← two_mul]
    exact low small
  rw [if_neg small]
  by_cases big : 9 ≤ u
  · have late : 9 ≤ v := by linear_combination step + 2*big
    rw [if_neg (lt_of_lt_of_le (by norm_num : (6:ℝ)<9) big).not_ge,if_pos big,if_pos late]
    linear_combination high big
  have bound : 3 ≤ 5 - 2*y := by linear_combination 2*b.2
  by_cases early : u ≤ 6
  · rw [if_pos early,← two_mul]
    have h : 2*x ≤ 2 := by linear_combination 2*a.2
    split
    · exact h.trans ((by norm_num : (2:ℝ) ≤ 3).trans bound)
    exact h
  have late : 9 ≤ v := by
    have h := le_of_not_ge early
    linear_combination step + 2*h
  rw [if_neg early,if_neg big,if_pos late]
  exact (show 2+x ≤ 3 by linear_combination a.2).trans bound

theorem log_gain (sp : 0 < s) (step : 2*s ≤ t) (small : t*x ≤ 6) :
    Real.log 2 ≤ 8*Real.log (t/s) + (s-t)*x := by
  have tp := (mul_pos zero_lt_two sp).trans_le step
  have half : s/t ≤ 1/2 := (div_le_div_iff₀ tp zero_lt_two).mpr (by rwa [one_mul,mul_comm])
  have l := Real.log_le_sub_one_of_pos (div_pos sp tp)
  rw [← inv_div,Real.log_inv,inv_div] at l
  have k := mul_le_mul_of_nonneg_right small
    (sub_nonneg.mpr (half.trans (by norm_num : (1:ℝ)/2 ≤ 1)))
  have e : t*x*(1-s/t) = (t-s)*x := by field_simp
  rw [e] at k
  linear_combination 8*l + k + 2*half + Real.log_le_sub_one_of_pos (zero_lt_two : (0:ℝ)<2)

theorem log_loss (sp : 0 < s) (step : 2*s ≤ t) (big : 9 ≤ s*x) :
    Real.log 2 + (8*Real.log (t/s) + (s-t)*x) ≤ 0 := by
  have two : 2 ≤ t/s := (le_div_iff₀ sp).mpr step
  have l := Real.log_le_sub_one_of_pos (zero_lt_two.trans_le two)
  have k := mul_le_mul_of_nonneg_right big (sub_nonneg.mpr (one_le_two.trans two))
  have e : s*x*(t/s-1) = (t-s)*x := by field_simp
  rw [e] at k
  linear_combination 8*l + k + two + Real.log_le_sub_one_of_pos (zero_lt_two : (0:ℝ)<2)

theorem move (single : ∀ᵐ e ∂μ, e = x) (sp : 0 < s) (tp : 0 < t) :
    curve μ t = Real.exp (8 * Real.log (t/s) + (s-t)*x) * curve μ s := by
  have h := Real.exp_nat_mul (Real.log (t/s)) 8
  rw [Real.exp_log (div_pos tp sp)] at h
  norm_num at h
  rw [Real.exp_add,h,curve,curve,from_support single s t]
  field_simp

#print axioms capacity_step
#print axioms move

theorem packed_step (single : ∀ᵐ e ∂μ, e = x)
    (ok : ∀ r, 0 < r → curve μ r ≤ 1) (sp : 0 < s) (step : 2*s ≤ t) :
    capacity (s*x) (curve μ s) + curve μ s ≤ capacity (t*x) (curve μ t) := by
  have tp := (mul_pos zero_lt_two sp).trans_le step
  have nn (r : ℝ) (rp : 0 < r) : 0 ≤ curve μ r :=
    mul_nonneg (pow_pos rp 8).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  by_cases neg : x < 0
  · have small (r : ℝ) (rp : 0 < r) : r*x ≤ 6 :=
      (mul_neg_of_pos_of_neg rp neg).le.trans (by norm_num)
    rw [capacity,capacity,if_pos (small s sp),if_pos (small t tp),← two_mul,move single sp tp]
    have gain := Real.exp_le_exp.mpr (log_gain sp step (small t tp))
    rw [Real.exp_log zero_lt_two] at gain
    exact mul_le_mul_of_nonneg_right gain (nn _ sp)
  refine capacity_step ⟨nn _ sp,ok _ sp⟩ ⟨nn _ tp,ok _ tp⟩ ?_ ?_ ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right step (le_of_not_gt neg)
  · intro small
    rw [move single sp tp]
    have gain := Real.exp_le_exp.mpr (log_gain sp step small)
    rw [Real.exp_log zero_lt_two] at gain
    exact mul_le_mul_of_nonneg_right gain (nn _ sp)
  intro big
  rw [move single sp tp,← mul_assoc]
  have fall := Real.exp_le_one_iff.mpr (log_loss sp step big)
  rw [Real.exp_add,Real.exp_log zero_lt_two] at fall
  exact mul_le_of_le_one_left (nn _ sp) fall

theorem packed (single : ∀ᵐ e ∂μ, e = x)
    (ok : ∀ r, 0 < r → curve μ r ≤ 1)
    (r : ℕ → ℝ) (rp : ∀ n, 0 < r n) (step : ∀ n, 2*r n ≤ r (n+1)) (N : ℕ) :
    ∑ j ∈ Finset.range N, curve μ (r j) ≤ 5 := by
  let f := fun n => capacity (r n*x) (curve μ (r n))
  have bd (n) : 0 ≤ f n ∧ f n ≤ 5 := capacity_bounds _ ⟨mul_nonneg (pow_pos (rp n) 8).le
    (integral_nonneg fun _ => (Real.exp_pos _).le), ok _ (rp n)⟩
  have pay (n) : curve μ (r n) ≤ f (n+1) - f n :=
    le_sub_iff_add_le'.mpr (packed_step single ok (rp n) (step n))
  have h := Finset.sum_le_sum (s := Finset.range N) fun j _ => pay j
  rw [Finset.sum_range_sub] at h
  exact h.trans ((sub_le_self _ (bd 0).1).trans (bd N).2)

#print axioms packed

theorem packed_reverse (single : ∀ᵐ e ∂μ, e = x)
    (ok : ∀ r, 0 < r → curve μ r ≤ 1)
    (r : ℕ → ℝ) (rp : ∀ n, 0 < r n) (step : ∀ n, 2*r (n+1) ≤ r n) (N : ℕ) :
    ∑ j ∈ Finset.range N, curve μ (r (j+1)) ≤ 5 := by
  let f := fun n => capacity (r n*x) (curve μ (r n))
  have bd (n) : 0 ≤ f n ∧ f n ≤ 5 := capacity_bounds _ ⟨mul_nonneg (pow_pos (rp n) 8).le
    (integral_nonneg fun _ => (Real.exp_pos _).le), ok _ (rp n)⟩
  have pay (n) : curve μ (r (n+1)) ≤ f n - f (n+1) :=
    le_sub_iff_add_le'.mpr (packed_step single ok (rp _) (step n))
  have h := Finset.sum_le_sum (s := Finset.range N) fun j _ => pay j
  rw [Finset.sum_range_sub'] at h
  exact h.trans ((sub_le_self _ (bd N).1).trans (bd 0).2)

variable {I : Type*} {U : Ultrafilter I} {r p : I → ℝ}

theorem moving_weight (fine : Tendsto r (U : Filter I) (𝓝[>] 0))
    (ratio : Tendsto p (U : Filter I) (𝓝 t)) (tp : 0 < t) :
    Tendsto (fun i => zoomWeight (p i*r i) / zoomWeight (r i)) (U : Filter I) (𝓝 (t^8)) := by
  have high := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp fine)
  have small := (ratio.log tp.ne').div_atTop high
  have law := (ratio.pow 8).mul ((small.const_sub 1).pow 2)
  rw [sub_zero,one_pow,mul_one] at law
  refine law.congr' ?_
  filter_upwards [fine.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),
    ratio.eventually (lt_mem_nhds tp)] with i hr hp
  have lp := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hr.1,hr.2⟩)
  simp only [Function.comp_apply,zoomWeight,mul_inv,Real.log_mul (inv_ne_zero hp.ne')
    (inv_ne_zero hr.1.ne'),Real.log_inv (p i)]
  rw [mul_pow,mul_div_mul_comm,mul_div_cancel_right₀ _ (pow_pos hr.1 8).ne',
    ← div_pow,add_div,div_self lp.ne',neg_div,neg_add_eq_sub]

theorem moving_read (H : ℝ → ℝ) (mono : AntitoneOn H (Set.Ioi 0))
    (fine : Tendsto r (U : Filter I) (𝓝[>] 0))
    (phys : UV.Physical H (U.map r) μ)
    (ratio : Tendsto p (U : Filter I) (𝓝 t)) (tp : 0 < t) :
    Tendsto (fun i => normalized H (p i*r i)) (U : Filter I) (𝓝 (curve μ t)) := by
  have fixed (a : ℝ) (ha : 0 < a) :
      Tendsto (fun i => zoomWeight (r i)*H (a*r i)) (U : Filter I) (𝓝 (energyRead μ a)) := by
    have h := phys.2.2.2.2 a ha
    change Tendsto _ (Filter.map r (U : Filter I)) _ at h
    exact tendsto_map'_iff.mp h
  have cont := energyRead_continuous phys.2.1 phys.2.2.1 tp
  have read : Tendsto (fun i => zoomWeight (r i)*H (p i*r i)) (U : Filter I)
      (𝓝 (energyRead μ t)) := by
    apply tendsto_order.mpr
    constructor
    · intro a lt
      obtain ⟨q,tq,big⟩ := ((show ∀ᶠ q in 𝓝[>] t, t < q from self_mem_nhdsWithin).and
        ((cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds lt))).exists
      filter_upwards [fine.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),
        ratio.eventually (Ioo_mem_nhds tp tq),
        (fixed q (tp.trans tq)).eventually (lt_mem_nhds big)] with i hr hq hi
      exact hi.trans_le (mul_le_mul_of_nonneg_left (mono (mul_pos hq.1 hr.1)
        (mul_pos (tp.trans tq) hr.1) (mul_le_mul_of_nonneg_right hq.2.le hr.1.le))
        (zoomWeight_pos hr.1 hr.2).le)
    intro b lt
    obtain ⟨q,⟨qp,qt⟩,low⟩ := ((show ∀ᶠ q in 𝓝[<] t, q ∈ Set.Ioo 0 t from Ioo_mem_nhdsLT tp).and
      ((cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds lt))).exists
    filter_upwards [fine.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)),
      ratio.eventually (lt_mem_nhds qt),(fixed q qp).eventually (gt_mem_nhds low)] with i hr hq hi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mono (mul_pos qp hr.1)
      (mul_pos (qp.trans hq) hr.1) (mul_le_mul_of_nonneg_right hq.le hr.1.le))
      (zoomWeight_pos hr.1 hr.2).le) hi
  refine ((moving_weight fine ratio tp).mul read).congr' ?_
  filter_upwards [fine.eventually (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1))] with i h
  rw [normalized,← mul_assoc,div_mul_cancel₀ _ (zoomWeight_pos h.1 h.2).ne']

#print axioms moving_read

/-- Each step may choose a different refinement in the range [2,L]. -/
def ScheduleOK (L : ℝ) (a : ℕ → ℕ) : Prop :=
  ∀ j, 2 * radius (a (j+1)) ≤ radius (a j) ∧
    radius (a j) ≤ L * radius (a (j+1))

def relative (a : ℕ → ℕ) (j : ℕ) := radius (a j) / radius (a 0)

variable {L : ℝ} {a : ℕ → ℕ}

theorem ScheduleOK.lower (ok : ScheduleOK L a) : 2 ≤ L :=
  le_of_mul_le_mul_right ((ok 0).1.trans (ok 0).2) (radius_positive _)

theorem ScheduleOK.positive (ok : ScheduleOK L a) : 0 < L :=
  lt_of_lt_of_le (by norm_num) ok.lower

private def doubling : ℕ → ℕ
  | 0 => 0
  | j+1 => 2 * doubling j + 1

private theorem doubling_ok (le : 2 ≤ L) : ScheduleOK L doubling := by
  intro j
  have eq : 2 * radius (doubling (j+1)) = radius (doubling j) := by
    rw [doubling, radius, radius]
    push_cast
    rw [show 2 * (doubling j : ℝ) + 1 + 1 = 2 * ((doubling j : ℝ) + 1) by ring,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
  exact ⟨eq.le,eq.ge.trans (mul_le_mul_of_nonneg_right le (radius_positive _).le)⟩

theorem ratio_bounds (ok : ScheduleOK L a) (j : ℕ) :
    relative a j ∈ Set.Icc (L⁻¹ ^ j) 1 := by
  have lp := ok.positive
  unfold relative
  induction j with
  | zero => rw [div_self (radius_positive _).ne',pow_zero]; exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    obtain ⟨l,h⟩ := ok j
    have dec : radius (a (j+1)) ≤ radius (a j) :=
      (le_mul_of_one_le_left (radius_positive _).le one_le_two).trans l
    refine ⟨?_,(div_le_div_of_nonneg_right dec (radius_positive _).le).trans ih.2⟩
    rw [pow_succ',inv_mul_le_iff₀ lp,← mul_div_assoc]
    exact ih.1.trans (div_le_div_of_nonneg_right h (radius_positive _).le)

theorem moving_scales {A : I → ℕ → ℕ}
    (valid : ∀ i, ScheduleOK L (A i)) (V : Ultrafilter I) :
    ∃ z : ℕ → ℝ, (∀ j, 0 < z j) ∧ (∀ j, 2*z (j+1) ≤ z j) ∧
      ∀ j, Tendsto (fun i => relative (A i) j) (V : Filter I) (𝓝 (z j)) := by
  obtain ⟨i, _⟩ := (Eventually.of_forall (f := (V : Filter I)) fun _ => True.intro).exists
  have lp := (valid i).positive
  have each (j : ℕ) : ∃ b ∈ Set.Icc (L⁻¹ ^ j) 1,
      Tendsto (fun i => relative (A i) j) (V : Filter I) (𝓝 b) :=
    isCompact_Icc.ultrafilter_le_nhds (V.map fun i => relative (A i) j) (by
      change Filter.map _ (V : Filter I) ≤ 𝓟 _
      exact le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall fun i =>
        ratio_bounds (valid i) j)))
  choose z bound lim using each
  refine ⟨z,fun j => (pow_pos (inv_pos.mpr lp) j).trans_le (bound j).1,?_,lim⟩
  intro j
  refine le_of_tendsto_of_tendsto ((lim (j+1)).const_mul 2) (lim j) ?_
  filter_upwards with i
  unfold relative
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (valid i j).1 (radius_positive _).le

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hg : g.IsSimple) (hs : 0 < slope)
local notation "X" => visible B Q hg hs

include B Q hg hs in
theorem moving_prices {T : I → ℕ → ℕ}
    (valid : ∀ i, ScheduleOK L (T i))
    (far : Tendsto (fun i => T i 0) (U : Filter I) atTop) :
    ∃ (μ : Measure ℝ) (z : ℕ → ℝ), UV.LimitMeasure (energyRead X) μ ∧
      (∀ j, 0 < z j) ∧ (∀ j, 2*z (j+1) ≤ z j) ∧
      ∀ j, Tendsto (fun i => price S (T i j)) (U : Filter I) (𝓝 (curve μ (z j))) := by
  let r := fun i => radius (T i 0)
  have fine : Tendsto r (U : Filter I) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_small.comp far,Eventually.of_forall fun _ => radius_positive _⟩
  obtain ⟨μ,_,phys,_⟩ := shared B Q hg hs (U := U.map r) fine
  obtain ⟨z,p,step,lim⟩ := moving_scales valid U
  refine ⟨μ,z,⟨U.map r,fine,phys⟩,p,step,?_⟩
  intro j
  have h := moving_read _ (monotone B Q hs hg) fine phys (lim j) (p j)
  have rad : Tendsto (fun i => radius (T i j)) (U : Filter I) (𝓝[>] 0) := by
    have bound := (lim j).mul (fine.mono_right nhdsWithin_le_nhds)
    rw [mul_zero] at bound
    refine tendsto_nhdsWithin_iff.mpr ⟨bound.congr ?_,Eventually.of_forall fun _ => radius_positive _⟩
    intro i
    exact div_mul_cancel₀ _ (radius_positive _).ne'
  have sum := h.add ((Source.constant_limit (Source.stationaryWeight B Q hg hs)).comp rad)
  rw [add_zero] at sum
  refine sum.congr fun i => ?_
  simp only [Function.comp_apply,price,physical_pair B Q hs hg,relative,r,
    div_mul_cancel₀ _ (radius_positive _).ne',normalized,mul_add]

#print axioms moving_prices

theorem strict_schedule (ok : ScheduleOK L a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_contra! h
  have p := radius_positive (a (n+1))
  have le := (ok n).1.trans (radius_anti h)
  rw [two_mul] at le
  exact (lt_add_of_pos_right _ p).not_ge le

include B Q hg hs in
theorem family_block (sing : UniformDet X 0) (N : ℕ)
    {b : ℝ} (bp : 5 < b) :
    ∃ K : ℕ, ∀ a : ℕ → ℕ, ScheduleOK L a → K ≤ a 0 →
      ∑ j ∈ Finset.range N, price S (a (j+1)) < b := by
  by_contra! bad
  choose T valid start high using bad
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have fine : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have far : Tendsto (fun i => T i 0) (V : Filter ℕ) atTop :=
    (tendsto_atTop_mono start tendsto_id).mono_left fine
  obtain ⟨σ,z,mem,pos,step,lim⟩ := moving_prices B Q hg hs valid far
  have det := sing σ mem
  obtain ⟨_,_,h⟩ := mem
  have upper := packed_reverse (singular_support h.2.2.1 h.2.1 det) h.2.2.2.1 z pos step N
  have lower := ge_of_tendsto (tendsto_finsetSum (Finset.range N) fun j _ => lim (j+1))
    (Eventually.of_forall high)
  exact bp.not_ge (lower.trans upper)

theorem block_average {f : ℕ → ℝ} {b ε : ℝ} (bp : 0 ≤ b) (bound : ∀ n, f n ≤ b)
    (ep : 0 < ε) {N K : ℕ} (np : 0 < N)
    (blocks : ∀ a : ℕ → ℕ, ScheduleOK L a → K ≤ a 0 →
      ∑ j ∈ Finset.range N, f (a (j+1)) ≤ ε * N)
    (ok : ScheduleOK L a) (n : ℕ) :
    ∑ j ∈ Finset.range n, f (a j) ≤ ε*n + ((K+N:ℕ):ℝ)*b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ K+N
    · have h := Finset.sum_le_sum (s := Finset.range n) (fun j _ => bound (a j))
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
      exact h.trans (le_add_of_nonneg_of_le (mul_nonneg ep.le (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) bp))
    let d := n-N-1
    have split : n = d+1+N := by unfold d; omega
    have lt : d+1 < n := by omega
    have late : K ≤ a d := (show K ≤ d by omega).trans ((strict_schedule ok).id_le d)
    have tail := blocks (fun j => a (d+j)) (fun j => ok (d+j)) late
    rw [split,Finset.sum_range_add]
    have te : ∑ j ∈ Finset.range N, f (a (d+1+j)) ≤ ε * N := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) tail
      intro j _
      rw [show d+1+j = d+(j+1) by omega]
    refine (add_le_add (ih _ lt) te).trans_eq ?_
    rw [Nat.cast_add (d+1) N,mul_add _ (↑(d+1:ℕ) : ℝ) _,add_right_comm]

include B Q hg hs in
theorem vanishing_average (sing : UniformDet X 0) {ε : ℝ} (ep : 0 < ε) :
    ∃ M : ℕ, ∀ n ≥ M, ∀ a : ℕ → ℕ, ScheduleOK L a →
      ∑ j ∈ Finset.range n, price S (a j) < ε * n := by
  have bd : IsBoundedUnder (· ≤ ·) atTop (price S) :=
    ⟨1,eventually_map.mpr ((visited B Q hg hs).mono fun _ h => h.2)⟩
  obtain ⟨b,cap⟩ := bd.bddAbove_range
  have bound (n : ℕ) : price S n ≤ b := cap (Set.mem_range_self n)
  have bp := (ordered B Q hs 0).1.trans (bound 0)
  obtain ⟨N,big⟩ := exists_nat_gt (5 / (ε/2))
  have np : 0 < N := Nat.cast_pos (α := ℝ) |>.mp
    ((div_pos (by norm_num : (0:ℝ)<5) (half_pos ep)).trans big)
  obtain ⟨K,h⟩ := family_block B Q hg hs (L := L) sing N ((div_lt_iff₀' (half_pos ep)).mp big)
  obtain ⟨M,large⟩ := exists_nat_gt (((K+N:ℕ):ℝ)*b / (ε/2))
  refine ⟨M,?_⟩
  intro n mn a ok
  have k := (div_lt_iff₀' (half_pos ep)).mp (large.trans_le (Nat.cast_le.mpr mn))
  refine (block_average bp bound (half_pos ep) np (K := K)
    (fun t ht late => (h t ht late).le) ok n).trans_lt ?_
  exact (add_lt_add_right k _).trans_eq (by rw [← add_mul,add_halves])

#print axioms family_block
#print axioms vanishing_average

theorem offset_schedule (ok : ScheduleOK L a) (d : ℕ) :
    ScheduleOK L (fun j => a (d+j)) := fun j => ok (d+j)

private theorem many_hits {f : ℕ → ℝ} {b : ℝ} (nn : ∀ n, 0 ≤ f n)
    (K M : ℕ) (hit : ∀ j < M*(K+1), ∃ k ≤ K, b ≤ f (j+k)) :
    (M:ℝ)*b ≤ ∑ j ∈ Finset.range (M*(K+1)), f j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,Nat.cast_succ,add_mul,one_mul]
    rw [Nat.succ_mul] at hit
    refine add_le_add (ih (fun j hj => hit j (hj.trans_le (Nat.le_add_right _ _)))) ?_
    obtain ⟨k,le,high⟩ := hit (m*(K+1)) (Nat.lt_add_of_pos_right (Nat.succ_pos K))
    exact high.trans (Finset.single_le_sum (f := fun j => f (m*(K+1)+j))
      (fun _ _ => nn _) (Finset.mem_range.mpr (Nat.lt_succ_of_le le)))

include B Q hg hs in
theorem quiet_windows (sing : UniformDet X 0)
    {b : ℝ} (bp : 0 < b) (K : ℕ) :
    ∃ R : ℕ, ∀ a : ℕ → ℕ, ScheduleOK L a → ∀ d : ℕ, ∃ j < R,
      ∀ k ≤ K, price S (a (d+j+k)) < b := by
  have den : 0 < ((K+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  obtain ⟨M,small⟩ := vanishing_average B Q hg hs (L := L) sing (div_pos bp den)
  let R := (M+1)*(K+1)
  have large : M ≤ R := (Nat.le_succ M).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  refine ⟨R,?_⟩
  intro a ok d
  by_contra! none
  have low := many_hits (f := fun j => price S (a (d+j))) (b := b)
    (fun n => (ordered B Q hs _).1) K (M+1) (by simpa only [Nat.add_assoc] using none)
  have hi := small R large _ (offset_schedule ok d)
  apply hi.not_ge
  have e : b / ((K+1:ℕ):ℝ) * R = (↑(M+1:ℕ):ℝ)*b := by
    unfold R
    rw [Nat.cast_mul,mul_left_comm,div_mul_cancel₀ _ den.ne']
  rw [e]
  exact low

open PisotSpec.AdelicSadic SadicGeomContext
open NativePisotInterface.Singular.Past.Wilson (core core_live core_open returnsAt return_span decoded_returns)
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

include B Q hg hs in
theorem phase_windows (sing : UniformDet X 0)
    {b : ℝ} (bp : 0 < b) (N : ℕ)
    {O : Set (C).GroupSpace} (op : IsOpen O) (live : O.Nonempty) :
    ∃ R : ℕ, ∀ a : ℕ → ℕ, ScheduleOK L a → ∀ y : (C).GroupSpace,
      ∀ m : ℕ, ∃ j, m ≤ j ∧ j ≤ m+R ∧ y ∈ returnsAt axis O j ∧
        ∀ k ≤ N, price S (a (j+k)) < b := by
  obtain ⟨D,visit⟩ := return_span axis op live
  obtain ⟨R,silent⟩ := quiet_windows B Q hg hs (L := L) sing bp (D+N)
  refine ⟨R+D,?_⟩
  intro a ok y m
  obtain ⟨j,jr,small⟩ := silent a ok m
  obtain ⟨u,lo,hi,hit⟩ := visit y (m+j)
  refine ⟨u,by omega,by omega,hit,?_⟩
  intro k hk
  have e : u+k = m+j+(u+k-(m+j)) := by omega
  rw [e]
  exact small _ (by omega)

include B Q hg hs in
theorem observer_windows (sing : UniformDet X 0) :
    ∀ᵐ y ∂(C).haar, ∀ q N : ℕ, ∀ b : ℝ, 0 < b →
      ∃ R : ℕ, ∀ a : ℕ → ℕ, ScheduleOK L a → ∀ m : ℕ, ∃ j, m ≤ j ∧ j ≤ m+R ∧
        (∀ n : ℕ, n < q →
          ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ) + j) =
          ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ))) ∧
        ∀ k ≤ N, price S (a (j+k)) < b := by
  filter_upwards [core_live seq hd axis,decoded_returns seq hd axis] with y hy decode
  intro q N b bp
  obtain ⟨R,hit⟩ := phase_windows B Q hg hs axis (L := L) sing bp N
    (core_open seq hd axis ((C).decode seq hd axis rfl y) q) ⟨y,hy q⟩
  refine ⟨R,?_⟩
  intro a ok m
  obtain ⟨j,lo,hi,mem,small⟩ := hit a ok y m
  exact ⟨j,lo,hi,(decode q j).mp mem,small⟩

#print axioms quiet_windows
#print axioms observer_windows

open scoped InnerProductSpace

def pairPower (T : Row g slope m o hm F) (i j : ℕ) (u v : Moves) :=
  zoomWeight (radius i) * zoomWeight (radius j) *
    ‖T.kernel (positions u v (2*i) (2*j))‖^2

theorem same_norm (u : Moves) (j : ℕ) :
    ‖physical B Q u j‖ = ‖physical B Q 0 j‖ := by
  let R := SpaceTime.translations (native B Q)
  exact (congrArg norm (shift B Q u (states B.E.cut j)).symm).trans (R.unitary _ _)

include B Q hs in
theorem pair_control (i j : ℕ) {u v : Moves}
    (gen : genericPair (positions u v (2*i) (2*j))) :
    pairPower S i j u v ≤ price S i * price S j := by
  rw [pairPower,← projected B Q hs gen,price,price,modal B Q hs,modal B Q hs]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (physical B Q u (2*i)) (physical B Q v (2*j))) 2
  rw [same_norm B Q u,same_norm B Q v,mul_pow] at h
  have nn (k : ℕ) : 0 ≤ zoomWeight (radius k) :=
    mul_nonneg (pow_pos (radius_positive _) 8).le (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg (nn i) (nn j))).trans_eq (by ring)

include B Q hs in
theorem pair_attained (i : ℕ) :
    Tendsto (fun j => pairPower S i i 0 (approach j)) atTop (𝓝 (price S i ^ 2)) := by
  have h := (((observed_limit B Q hs (2*i) (2*i)).norm).pow 2).const_mul
    (zoomWeight (radius i) * zoomWeight (radius i))
  have e : ‖⟪physical B Q 0 (2*i),physical B Q 0 (2*i)⟫_ℂ‖ = ‖physical B Q 0 (2*i)‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖((‖physical B Q 0 (2*i)‖ : ℝ) : ℂ)^2‖ = _
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [e,← sq (zoomWeight (radius i))] at h
  rw [price,modal B Q hs,mul_pow]
  simpa only [pairPower,sq] using h

def audible (T : Row g slope m o hm F) (a : ℕ → ℕ) (n N : ℕ) (b : ℝ) : Prop :=
  ∃ j ≤ N, ∃ k ≤ N, ∃ u v : Moves,
    genericPair (positions u v (2*a (n+j)) (2*a (n+k))) ∧
    b ≤ pairPower T (a (n+j)) (a (n+k)) u v

include B Q hs hg in
theorem silent_returns (sing : UniformDet X 0) :
    ∀ᵐ y ∂(C).haar, ∀ q N : ℕ, ∀ b : ℝ, 0 < b →
      ∃ R : ℕ, ∀ a : ℕ → ℕ, ScheduleOK L a → ∀ m : ℕ, ∃ j, m ≤ j ∧ j ≤ m+R ∧
        (∀ n : ℕ, n < q →
          ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ) + j) =
          ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ))) ∧
        ¬ audible S a j N b := by
  filter_upwards [observer_windows B Q hg hs seq hd axis (L := L) sing] with y silent
  intro q N b bp
  obtain ⟨R,windows⟩ := silent q N _ (Real.sqrt_pos.mpr bp)
  refine ⟨R,?_⟩
  intro a ok m
  obtain ⟨j,lo,hi,hit,small⟩ := windows a ok m
  refine ⟨j,lo,hi,hit,?_⟩
  rintro ⟨u,hu,v,hv,x,z,gen,large⟩
  have lt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (small u hu).le (small v hv)
    (ordered B Q hs _).1 (Real.sqrt_pos.mpr bp)
  rw [Real.mul_self_sqrt bp.le] at lt
  exact lt.not_ge (large.trans (pair_control B Q hs _ _ gen))

#print axioms pair_control
#print axioms pair_attained
#print axioms silent_returns

def recurringPair (T : Row g slope m o hm F) (L : ℝ) : Prop :=
  ∃ᶠ y in ae (C).haar, ∃ q N : ℕ, ∃ b : ℝ, 0 < b ∧
    ∃ a : ℕ → ℕ, ScheduleOK L a ∧ ∀ᶠ j : ℕ in atTop,
      (∀ n : ℕ, n < q →
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ) + j) =
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ))) →
      audible T a j N b

include B Q hg hs in
theorem no_recurrence (sing : UniformDet X 0) :
    ¬ recurringPair seq hd axis S L := by
  intro live
  obtain ⟨y,⟨q,N,b,bp,a,ok,returns⟩,quiet⟩ := (live.and_eventually
    (silent_returns B Q hg hs seq hd axis (L := L) sing)).exists
  obtain ⟨m,all⟩ := eventually_atTop.mp returns
  obtain ⟨_,hit⟩ := quiet q N b bp
  obtain ⟨j,le,_,mem,no⟩ := hit a ok m
  exact no (all j le mem)

include B Q hs in
theorem sustained {c : ℝ} (cp : 0 < c) (lim : Tendsto (price S) atTop (𝓝 c)) :
    ∀ᶠ i in atTop, ∃ v : Moves, genericPair (positions 0 v (2*i) (2*i)) ∧
      c^2/4 ≤ pairPower S i i 0 v := by
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self cp))] with i hi
  have lt : c^2/4 < price S i ^ 2 := by
    rw [show c^2/4 = (c/2)^2 by ring]
    exact pow_lt_pow_left₀ hi (half_pos cp).le (by decide)
  obtain ⟨j,hj⟩ := ((pair_attained B Q hs i).eventually (lt_mem_nhds lt)).exists
  exact ⟨approach j,generic_approach _ _ _,hj.le⟩

include B Q hg hs in
theorem history_iff :
    ((∀ u v : ℝ, 0 ≤ u → u < v → ¬ Set.Icc u v ⊆ marks (levelDet X)) ∧
      recurringPair seq hd axis S L) ↔
      2 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ Tendsto (price S) atTop (𝓝 c) := by
  constructor
  · rintro ⟨narrow,event⟩
    obtain ⟨_,_,_,_,_,_,valid,_⟩ := event.exists
    refine ⟨valid.lower,?_⟩
    rcases determinant_alternatives B Q hg hs with yes|⟨dead,_⟩|⟨u,v,p,lt,wide⟩
    · exact yes
    · exact (no_recurrence B Q hg hs seq hd axis dead event).elim
    rw [discrete_area B Q hg hs] at wide
    exact (narrow u v p lt wide).elim
  rintro ⟨le,c,cp,lim⟩
  refine ⟨((across_iff B Q hg hs).mpr ⟨c,cp,lim⟩).1,?_⟩
  apply Eventually.frequently
  filter_upwards with y
  refine ⟨1,0,c^2/4,by positivity,doubling,doubling_ok le,?_⟩
  filter_upwards [(strict_schedule (doubling_ok le)).tendsto_atTop.eventually
    (sustained B Q hs cp lim)] with j hit
  intro _
  obtain ⟨v,gen,ge⟩ := hit
  exact ⟨0,le_rfl,0,le_rfl,0,v,gen,ge⟩

#print axioms history_iff

/- One sequence of return indices handles every finite depth, both time
offsets, and every choice of separated spatial observations. -/
include B Q hg hs in
theorem shared_vanishing (sing : UniformDet X 0) :
    ∀ᵐ y ∂(C).haar, ∀ a : ℕ → ℕ, ScheduleOK L a → ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      (∀ n : ℕ, ∀ᶠ i in atTop,
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ) + r i) =
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ¬ audible S a (r i) i ε := by
  filter_upwards [silent_returns B Q hg hs seq hd axis (L := L) sing] with y silent
  intro a ok
  have pick (i : ℕ) : ∃ j : ℕ, i ≤ j ∧
      (∀ n : ℕ, n < i →
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ) + j) =
        ((C).decode seq hd axis rfl y).val (-1 - (n:ℤ))) ∧
      ¬ audible S a j i (radius i) := by
    obtain ⟨_,f⟩ := silent i i _ (radius_positive i)
    obtain ⟨j,le,_,mem,no⟩ := f a ok i
    exact ⟨j,le,mem,no⟩
  choose r large mem small using pick
  refine ⟨r,tendsto_atTop_mono large tendsto_id,?_,?_⟩
  · intro n
    filter_upwards [eventually_gt_atTop n] with i h
    exact mem i n h
  intro ε ep
  filter_upwards [radius_small.eventually (gt_mem_nhds ep)] with i hi
  rintro ⟨j,hj,k,hk,u,v,gen,ge⟩
  exact small i ⟨j,hj,k,hk,u,v,gen,hi.le.trans ge⟩

#print axioms shared_vanishing
end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull.Tangent.Rigidity

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime SpaceTime Connected
open Orbit Orbit.Branch Bands.Wordwise Waiting.Horizon
open UV.Recut (radius radius_positive radius_small)
open scoped Classical
noncomputable section
open SpaceTime.Source LocalHull LocalHull.Tangent

open PisotSpec.AdelicSadic

theorem joint_from_observer_returns {d : ℕ} [NeZero d] {E : Family d}
    (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
    (input : ∀ g : GaugeGroup, ∀ hg : g.IsSimple, ∃ slope : ℝ, ∃ hs : 0 < slope,
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o r : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (Q : Translation B) (L : RatioLimit g slope m o r),
        (MobileFailure g slope m o → ∀ k, ∀ v : Letters (k+1), ∀ t : WilsonFamily.SeparatedTest (k+1),
          Active g slope m o v t → PersistentRows g slope m v t → DenseLines g slope m v t →
          TensorDemand g slope m v t → OrderDemand g slope m v t → PointDemand g slope m o v t →
          jointRows g slope m o v t →
          WordBudget.ScalarTails g slope m o v t ∧ WordBudget.GroupedBands g slope m o v t) ∧
        ((∀ u v : ℝ, 0 ≤ u → u < v →
            ¬ Set.Icc u v ⊆ marks (Rigidity.levelDet (visible B Q hg hs))) ∧
          (∃ Lmax, Rigidity.recurringPair seq hd axis S Lmax)) ∧
        ∀ c, ∀ pos : 0 < c, UVRead (fun t => c^2 * Source.observed B Q hg hs t) (target g) →
          ReadingsAt B Q hg hs L pos) :
    JointExistence := by
  apply joint_from_pairs
  intro g hg
  obtain ⟨s,hs,A,W,h⟩ := input g hg
  refine ⟨s,hs,A,W,?_⟩
  intro m o r hm F S row base rows K B Q L
  obtain ⟨pay,⟨narrow,Lmax,event⟩,build⟩ := h K B Q L
  have trace := (Rigidity.history_iff B Q hg hs seq hd axis (L := Lmax)).mp ⟨narrow,event⟩
  refine ⟨?_,trace.2,build⟩

  intro failure k v t active rowsLive lines tensor ordered
  exact pay failure k v t active rowsLive lines tensor ordered (active_point hg hs hm S.order active)
    (active_joint hg hs hm S.order active)

#print axioms joint_from_observer_returns
end
end NativePisotInterface.Singular.Past.Wilson
