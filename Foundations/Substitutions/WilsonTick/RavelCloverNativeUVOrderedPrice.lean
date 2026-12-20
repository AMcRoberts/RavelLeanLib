import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVGridScale

/-! # Exact separation of grid changes and physical motion

At radius 1/(i+1) first change to the next Wilson grid, then move to the
next radius on that same grid. The change of grid is absolutely summable.
The two terms of the physical motion use the same finite Wilson law.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {s : ℝ}

theorem radius_anti : Antitone radius := by
  intro i j le
  unfold radius
  exact inv_anti₀ (by positivity) (by gcongr)

theorem allowance_step (i : ℕ) :
    allowance i ≤ 2*(radius i - radius (i+1)) := by
  unfold allowance radius
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

namespace Schedule
variable (P : Schedule g slope m o)

/-- Using the even rows ensures that the two radii are resolved. -/
def raw (i : ℕ) := sample g slope m o (P.volume (2*i),P.mesh (2*i))
def diagonal (i : ℕ) := zoomWeight (radius i) * P.raw i (radius i)
def exchange (i : ℕ) := zoomWeight (radius i) *
  (P.raw (i+1) (radius i) - P.raw i (radius i))
def gain (i : ℕ) := zoomWeight (radius (i+1)) *
  (P.raw (i+1) (radius (i+1)) - P.raw (i+1) (radius i))
def loss (i : ℕ) := (zoomWeight (radius i) - zoomWeight (radius (i+1))) *
  P.raw (i+1) (radius i)
def motion (i : ℕ) := P.gain i - P.loss i

theorem step (i : ℕ) :
    P.diagonal (i+1) - P.diagonal i = P.exchange i + P.motion i := by
  unfold diagonal exchange motion gain loss
  ring

theorem across (i k : ℕ) :
    P.diagonal (i+k) - P.diagonal i =
      (∑ j ∈ Finset.range k, P.exchange (i+j)) +
      ∑ j ∈ Finset.range k, P.motion (i+j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc]
    linarith only [ih, P.step (i+k)]

theorem nonnegative (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) : 0 ≤ P.gain i ∧ 0 ≤ P.loss i := by
  let N := m (P.mesh (2*(i+1)))
  let p := o (P.volume (2*(i+1)))
  have large : 2*(i+1) ≤ N :=
    (P.meshes.id_le _).trans (L.meshMono.id_le _)
  have ip := radius_positive (i+1)
  have le := radius_anti (Nat.le_succ i)
  have start : 1 ≤ oddScale (radius (i+1)) N := by
    apply Nat.le_floor
    unfold radius
    push_cast
    have h : 2*((i:ℝ)+1) ≤ N := by exact_mod_cast large
    field_simp
    linarith
  have mono : oddScale (radius (i+1)) N ≤ oddScale (radius i) N :=
    Nat.floor_le_floor (by gcongr)
  have hi : 2*oddScale (radius i) N+1 ≤ (p+1)*(N+2) :=
    (address_fit (radius_positive i) fit).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p))
  obtain ⟨nn,cmp⟩ := read_order (g := g) hs.le N p start mono hi
  exact ⟨mul_nonneg (zoomWeight_pos ip (le.trans_lt (fit.trans_lt radius_lt))).le
    (sub_nonneg.mpr cmp),mul_nonneg (sub_nonneg.mpr (zoomWeight_mono ip le fit)) nn⟩

theorem raw_cost (L : Joint g slope m o F G) {i : ℕ}
    (lo : radius i ≤ s) (fit : s ≤ traceRadius) :
    |P.raw i s - G s| ≤ allowance i := by
  have sp := (radius_positive i).trans_le lo
  have le := radius_anti (show i ≤ 2*i by omega)
  have e := ((fixed L sp (fit.trans_lt radius_lt)).const_sub (P.raw i s)).abs
  refine (le_of_tendsto e ?_).trans (pow_le_pow_left₀ (radius_positive _).le le 2)
  filter_upwards [(P.stable (2*i)).2] with b h
  have q := h s ⟨le.trans lo,fit⟩
  rw [finite_eq _ _ _ _ _ sp fit,finite_eq _ _ _ _ _ sp fit] at q
  exact q

theorem exchange_bound (L : Joint g slope m o F G) (i : ℕ) (fit : radius i ≤ traceRadius) :
    |P.exchange i| ≤ zoomWeight (radius i) * (2*allowance i) := by
  have wp := zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)
  rw [exchange,abs_mul,abs_of_pos wp]
  apply mul_le_mul_of_nonneg_left _ wp.le
  apply (abs_sub_le _ (G (radius i)) _).trans
  rw [abs_sub_comm (G _),two_mul]
  have le := radius_anti (Nat.le_succ i)
  exact add_le_add ((P.raw_cost L le fit).trans
    (pow_le_pow_left₀ (radius_positive _).le le 2)) (P.raw_cost L le_rfl fit)

theorem gain_control (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) :
    P.gain i ≤ 1026*radius i := by
  have rp := radius_positive i
  have tp := radius_positive (i+1)
  have le := radius_anti (Nat.le_succ i)
  have sm := le.trans fit
  have wp := zoomWeight_pos tp (sm.trans_lt radius_lt)
  have eq : radius (i+1)+radius (i+1)*radius i = radius i := by
    unfold radius
    push_cast
    field_simp
  have b := physical_step hg hs L rp.le tp (eq.trans_le fit)
  rw [eq] at b
  have u := (abs_le.mp (P.raw_cost L (i := i+1) le_rfl sm)).2
  have v := (abs_le.mp (P.raw_cost L le fit)).1
  have c : allowance (i+1) ≤ radius i :=
    (show radius (i+1)^2 ≤ radius (i+1) from by nlinarith [sm.trans radius_lt.le]).trans le
  have w := mul_le_of_le_one_left (allowance_positive (i+1)).le (weight_unit tp sm)
  unfold gain
  linarith only [b,c,w,mul_le_mul_of_nonneg_left u wp.le,mul_le_mul_of_nonneg_left v wp.le]

theorem loss_control (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) :
    P.loss i ≤ 16*radius i := by
  have rp := radius_positive i
  have tp := radius_positive (i+1)
  have le := radius_anti (Nat.le_succ i)
  have sm := le.trans fit
  have wp := zoomWeight_pos rp (fit.trans_lt radius_lt)
  have eq : (1-radius (i+1))*radius i = radius (i+1) := by
    unfold radius
    push_cast
    field_simp
    ring
  have a := one_add_mul_le_pow (by linarith [radius_lt] : -2 ≤ -radius (i+1)) 8
  push_cast at a
  have ratio : (1-8*radius (i+1))*zoomWeight (radius i) ≤ zoomWeight (radius (i+1)) := by
    have e : 1-8*radius (i+1) ≤ (1-radius (i+1))^8 := by simpa [sub_eq_add_neg] using a
    apply (mul_le_mul_of_nonneg_right e wp.le).trans
    rw [zoomWeight,← mul_assoc,← mul_pow,eq, zoomWeight]
    have log := Real.log_pos (one_lt_inv_iff₀.mpr ⟨rp,fit.trans_lt radius_lt⟩)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ log.le
      (Real.log_le_log (inv_pos.mpr rp) (inv_anti₀ tp le)) 2) (by positivity)
  have small : allowance (i+1) ≤ 1 := pow_le_one₀ tp.le (sm.trans radius_lt.le)
  have c := (abs_le.mp (P.raw_cost L le fit)).2.trans small
  have upper : zoomWeight (radius i)*P.raw (i+1) (radius i) ≤ 2 := by
    linarith only [mul_le_mul_of_nonneg_left c wp.le,limit_cap L rp fit hg hs,weight_unit rp fit]
  have diff := sub_nonneg.mpr (zoomWeight_mono tp le fit)
  have price : zoomWeight (radius i) - zoomWeight (radius (i+1)) ≤
      8*radius i * zoomWeight (radius i) := by
    linarith only [ratio,mul_le_mul_of_nonneg_right le wp.le]
  unfold loss
  rcases le_total (P.raw (i+1) (radius i)) 0 with neg|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos diff neg).trans (by positivity)
  linarith only [mul_le_mul_of_nonneg_right price pos,mul_le_mul_of_nonneg_left upper rp.le]

theorem finite_variation_sq (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) :
    Summable (fun k => P.gain (i+k)^2 + P.loss (i+k)^2) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (budget_sum.mul_left (1026^2+16^2))
  intro k
  have le := radius_anti (Nat.le_add_left k i)
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  obtain ⟨g₀,l₀⟩ := P.nonnegative hs L _ sm
  have a := pow_le_pow_left₀ g₀ ((P.gain_control hg hs L _ sm).trans
    (mul_le_mul_of_nonneg_left le (by norm_num))) 2
  have b := pow_le_pow_left₀ l₀ ((P.loss_control hg hs L _ sm).trans
    (mul_le_mul_of_nonneg_left le (by norm_num))) 2
  exact (add_le_add a b).trans_eq (by unfold allowance; ring)

/-- The squared variation left after any starting level has a vanishing
tail, with both contributions accounted for before subtraction. -/
theorem square_tail (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) :
    (∑' k, (P.gain (i+k)^2 + P.loss (i+k)^2)) ≤
      2*(1026^2+16^2)*radius i := by
  let K : ℝ := 1026^2+16^2
  have kp : 0 < K := by unfold K; positivity
  have bound (k : ℕ) :
      (∑ j ∈ Finset.range k, (P.gain (i+j)^2 + P.loss (i+j)^2)) ≤
        2*K*(radius i - radius (i+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have sm := (radius_anti (Nat.le_add_right i k)).trans fit
      obtain ⟨g₀,l₀⟩ := P.nonnegative hs L _ sm
      have a := pow_le_pow_left₀ g₀ (P.gain_control hg hs L _ sm) 2
      have b := pow_le_pow_left₀ l₀ (P.loss_control hg hs L _ sm) 2
      have step : P.gain (i+k)^2 + P.loss (i+k)^2 ≤ K*allowance (i+k) :=
        (add_le_add a b).trans_eq (by unfold K allowance; ring)
      have price := step.trans (mul_le_mul_of_nonneg_left (allowance_step (i+k)) kp.le)
      rw [Finset.sum_range_succ,← Nat.add_assoc]
      linarith only [ih,price]
  apply le_of_tendsto (P.finite_variation_sq hg hs L i fit).hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun k => (bound k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (radius_positive _).le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) kp.le))

theorem finite_tail (L : Joint g slope m o F G) (i : ℕ) (fit : radius i ≤ traceRadius)
    (k : ℕ) :
    (∑ j ∈ Finset.range k, |P.exchange (i+j)|) ≤
      4*zoomWeight (radius i)*(radius i-radius (i+k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have le := radius_anti (Nat.le_add_right i k)
    have h := P.exchange_bound L (i+k) (le.trans fit)
    have b := zoomWeight_mono (radius_positive _) le fit
    have q := mul_le_mul_of_nonneg_right b (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (allowance_positive (i+k)).le)
    have a := mul_le_mul_of_nonneg_left (allowance_step (i+k))
      (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)).le
    rw [Finset.sum_range_succ,← Nat.add_assoc]
    linarith only [ih,h,q,a]

theorem exchange_tail (L : Joint g slope m o F G) (i : ℕ) (fit : radius i ≤ traceRadius) :
    Summable (fun j => |P.exchange (i+j)|) ∧
    (∑' j, |P.exchange (i+j)|) ≤ 4*zoomWeight (radius i)*radius i := by
  have b (k) := (P.finite_tail L i fit k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (radius_positive _).le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
        (zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)).le))
  have h := summable_of_sum_range_le (fun j => abs_nonneg (P.exchange (i+j))) b
  exact ⟨h,le_of_tendsto h.hasSum.tendsto_sum_nat (Eventually.of_forall b)⟩

theorem diagonal_error (L : Joint g slope m o F G) :
    Tendsto (fun i => P.diagonal i - zoomWeight (radius i)*G (radius i)) atTop (𝓝 0) := by
  have v := radius_small.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at v
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ v
  filter_upwards [radius_small.eventually (gt_mem_nhds radius_pos)] with i fit
  rw [diagonal,Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_pos
    (zoomWeight_pos (radius_positive i) (fit.trans radius_lt))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_unit (radius_positive i) fit.le)).trans
    (P.raw_cost L le_rfl fit.le)

end Schedule

/-- All intervening real radii are reached by the reciprocal sequence. -/
theorem between (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (sp : 0 < s) (small : 2*s ≤ traceRadius) :
    let r := radius ⌊s⁻¹⌋₊;
    -2048*s ≤ zoomWeight s*G s - zoomWeight r*G r ∧
    zoomWeight s*G s - zoomWeight r*G r ≤ (1+2*s)^8-1 := by
  intro r
  have rp : 0 < r := radius_positive _
  have rs : r ≤ s := (inv_le_comm₀ (by positivity : 0 < (⌊s⁻¹⌋₊:ℝ)+1) sp).mpr
    (Nat.lt_floor_add_one _).le
  have sl : s ≤ traceRadius := by linarith
  have lin : 2*s ≤ 1 := small.trans radius_lt.le
  have right : s ≤ r*(1+2*s) := by
    unfold r radius
    rw [le_inv_mul_iff₀ (by positivity)]
    have e := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr sp).le) sp.le
    rw [inv_mul_cancel₀ sp.ne'] at e
    linarith
  have fit : r+r*(2*s) ≤ traceRadius := by
    nlinarith only [rs,mul_le_mul_of_nonneg_left lin rp.le,small]
  have a := physical_step hg hs L (by positivity : 0 ≤ 2*s) rp fit
  have wp := zoomWeight_pos rp (rs.trans_lt (sl.trans_lt radius_lt))
  have q := (limit_order L hs sp (show s ≤ r+r*(2*s) by linarith)).2
  have nn := (limit_order L hs sp le_rfl).1
  have w := zoomWeight_mono rp rs sl
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_left q wp.le,mul_le_mul_of_nonneg_right w nn]
  have ratio : zoomWeight s ≤ (1+2*s)^8 * zoomWeight r := by
    have a := Real.log_pos (one_lt_inv_iff₀.mpr ⟨sp,sl.trans_lt radius_lt⟩)
    have b := Real.log_le_log (inv_pos.mpr sp) (inv_anti₀ rp rs)
    exact (mul_le_mul (pow_le_pow_left₀ sp.le right 8) (pow_le_pow_left₀ a.le b 2)
      (sq_nonneg _) (by positivity)).trans_eq (by unfold zoomWeight; ring)
  have u := mul_le_mul ratio (limit_order L hs rp rs).2 nn (by positivity)
  have k := mul_le_mul_of_nonneg_left (limit_cap L rp (rs.trans sl) hg hs)
    (sub_nonneg.mpr (one_le_pow₀ (by linarith : (1:ℝ) ≤ 1+2*s) (n := 8)))
  linarith only [u,k]

theorem all_times (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {A : ℝ} :
    UVRead G A ↔ Tendsto (fun i => zoomWeight (radius i)*G (radius i)) atTop (𝓝 A) := by
  have z : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  constructor
  · exact fun h => h.comp (tendsto_nhdsWithin_iff.mpr
      ⟨radius_small,Eventually.of_forall radius_positive⟩ : Tendsto radius atTop (𝓝[>] 0))
  intro h
  have idx : Tendsto (fun s : ℝ => ⌊s⁻¹⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  have l := z.const_mul (-2048)
  have u := (((z.const_mul 2).const_add 1).pow 8).sub_const 1
  rw [mul_zero] at l
  norm_num at u
  have e := (Ioc_mem_nhdsGT (half_pos radius_pos))
  have diff : Tendsto (fun s => zoomWeight s*G s -
      zoomWeight (radius ⌊s⁻¹⌋₊)*G (radius ⌊s⁻¹⌋₊)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    · filter_upwards [e] with s sm using (between hg hs L sm.1 (by linarith [sm.2])).1
    filter_upwards [e] with s sm using (between hg hs L sm.1 (by linarith [sm.2])).2
  have total := diff.add (h.comp idx)
  rw [zero_add] at total
  exact total.congr fun s => sub_add_cancel _ _

namespace Schedule
variable (P : Schedule g slope m o)

theorem diagonal_law (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {A : ℝ} : UVRead G A ↔ Tendsto P.diagonal atTop (𝓝 A) := by
  rw [all_times hg hs L]
  constructor
  · intro h
    have q := (P.diagonal_error L).add h
    rw [zero_add] at q
    exact q.congr fun _ => sub_add_cancel _ _
  intro h
  have q := h.sub (P.diagonal_error L)
  rw [sub_zero] at q
  exact q.congr fun _ => sub_sub_cancel _ _

/-- A signed sum of moves within individual Wilson laws. The entire grid
change has an absolutely convergent series with the explicit tail above. -/
theorem motion_law (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) {A : ℝ} :
    UVRead G A ↔ Tendsto (fun k => ∑ j ∈ Finset.range k, P.motion (i+j)) atTop
      (𝓝 (A - P.diagonal i - ∑' j, P.exchange (i+j))) := by
  have summ : Summable (fun j => P.exchange (i+j)) := (P.exchange_tail L i fit).1.of_abs
  have eq (k) := P.across i k
  rw [P.diagonal_law hg hs L]
  constructor
  · intro h
    have q := ((h.comp (show Tendsto (fun k : ℕ => i+k) atTop atTop from tendsto_atTop_mono (fun k => Nat.le_add_left k i) tendsto_id)).sub_const
      (P.diagonal i)).sub summ.hasSum.tendsto_sum_nat
    refine q.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [eq k,add_sub_cancel_left]
  intro h
  have q := (h.add summ.hasSum.tendsto_sum_nat).add_const (P.diagonal i)
  rw [sub_add_cancel,sub_add_cancel] at q
  apply (tendsto_add_atTop_iff_nat i).mp
  refine q.congr fun k => ?_
  rw [Nat.add_comm k i]
  linarith only [eq k]

/-- The transfer bill for an arbitrary finite interval of physical radii.
The telescoping correction has a uniform absolute bound for every endpoint. -/
theorem continuum_balance (L : Joint g slope m o F G)
    (i k : ℕ) (fit : radius i ≤ traceRadius) :
    |zoomWeight (radius (i+k))*G (radius (i+k)) - zoomWeight (radius i)*G (radius i)
      - ∑ j ∈ Finset.range k, P.motion (i+j)| ≤
      zoomWeight (radius i) * (4*radius i+2*allowance i) := by
  have a (n) (ok : radius n ≤ traceRadius) :
      |P.diagonal n - zoomWeight (radius n)*G (radius n)| ≤
        zoomWeight (radius n)*allowance n := by
    have wp := zoomWeight_pos (radius_positive n) (ok.trans_lt radius_lt)
    rw [diagonal,← mul_sub,abs_mul,abs_of_pos wp]
    exact mul_le_mul_of_nonneg_left (P.raw_cost L le_rfl ok) wp.le
  have le := radius_anti (Nat.le_add_right i k)
  have wp := zoomWeight_pos (radius_positive i) (fit.trans_lt radius_lt)
  have b := (a (i+k) (le.trans fit)).trans
    (mul_le_mul (zoomWeight_mono (radius_positive _) le fit)
      (pow_le_pow_left₀ (radius_positive _).le le 2)
      (allowance_positive (i+k)).le wp.le)
  rw [← show allowance i = radius i ^ 2 from rfl] at b
  have c := (Finset.abs_sum_le_sum_abs (fun j => P.exchange (i+j)) (Finset.range k)).trans
    (P.finite_tail L i fit k)
  have z := mul_nonneg wp.le (radius_positive (i+k)).le
  have eq := P.across i k
  apply abs_le.mpr
  constructor <;> linarith only [eq,z,(abs_le.mp b).1,(abs_le.mp b).2,
    (abs_le.mp c).1,(abs_le.mp c).2,(abs_le.mp (a i fit)).1,(abs_le.mp (a i fit)).2]

/-- Cauchy control on actual signed moves suffices for existence of a UV
coefficient. Positivity is a separate question about the value of the sum. -/
theorem motion_sum (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (i : ℕ) (fit : radius i ≤ traceRadius) {B : ℝ}
    (h : Tendsto (fun k => ∑ j ∈ Finset.range k, P.motion (i+j)) atTop (𝓝 B)) :
    ∃ A : ℝ, UVRead G A ∧
      |A - (P.diagonal i+B)| ≤ 4*zoomWeight (radius i)*radius i := by
  let C := ∑' j, P.exchange (i+j)
  refine ⟨P.diagonal i+B+C,(P.motion_law hg hs L i fit).mpr ?_,?_⟩
  · rw [show P.diagonal i+B+C-P.diagonal i-C=B by ring]
    exact h
  rw [add_sub_cancel_left]
  have e := P.exchange_tail L i fit
  exact (norm_tsum_le_tsum_norm (f := fun j => P.exchange (i+j)) (by
    simpa only [Real.norm_eq_abs] using e.1)).trans (by
      simpa only [Real.norm_eq_abs] using e.2)

end Schedule
end
end Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.motion_law
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.exchange_tail
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.continuum_balance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.motion_sum
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.finite_variation_sq
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Schedule.square_tail

