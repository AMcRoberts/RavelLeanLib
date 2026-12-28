import research.CausalCylinderRankOrbit

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.RankOrbit
open UV.Recut UV.Recut.SpectralBalance Bands.Wordwise
open MeasureTheory _root_.YangMills Filter Topology
open NativePisotInterface.Singular.Past.Wilson (exact_diagonal diagonal_law)
open scoped Classical
noncomputable section

variable {ν : History.Law} {i d k : ℕ}
  {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows) (hs : 0 < slope) (fit : radius i ≤ traceRadius)

local notation "signal" => NativePisotInterface.Singular.Past.Wilson.diagonal

def beginAt (ν : History.Law) (i d : ℕ) :=
  if 12 ≤ slots ν i d then d - (slots ν i d + 1)/2 else d

def reading (ν : History.Law) (i d : ℕ) := Real.log (signal ν (i+d))

def loss (ν : History.Law) (i d : ℕ) :=
  reading ν i (beginAt ν i d) - reading ν i d

theorem size_le (ν : History.Law) (i d : ℕ) : slots ν i d ≤ d+1 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)

theorem bounds_start (ν : History.Law) (i d : ℕ) :
    beginAt ν i d ≤ d ∧ d ≤ 2 * beginAt ν i d + 2 := by
  have := size_le ν i d
  unfold beginAt
  split <;> omega

theorem far (ν : History.Law) (i : ℕ) : Tendsto (beginAt ν i) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b+2)] with d hd
  have := (bounds_start ν i d).2
  omega

theorem separated (ν : History.Law) (i a : ℕ) :
    a ≤ beginAt ν i (nextCut ν i a) := by
  have le : a ≤ nextCut ν i a := Nat.le_add_right _ _
  have h := growth ν i _ _ le
  unfold beginAt nextCut at *
  split <;> omega

include hs fit in
theorem high_debit (start : beginAt C.law i d ≤ k) (stop : k < d) :
    (slots C.law i d : ℝ) * radius (i+d)^2 ≤ debit C.law i k := by
  have high : 12 ≤ slots C.law i d := by
    by_contra miss
    rw [beginAt,if_neg miss] at start
    exact stop.not_ge start
  rw [beginAt,if_pos high] at start
  have prev := growth C.law i (k+1) d stop
  have num : slots C.law i d + 22 ≤ 6 * slots C.law i (k+1) := by omega
  have val : (slots C.law i d : ℝ) + 22 ≤ 6 * count C.law i (k+1) := by
    rw [population]
    unfold slots at num
    exact_mod_cast num
  have t : radius (i+d)^2 ≤ tick (i+k) := by
    rw [sq,tick_eq]
    exact mul_le_mul (radius_anti (by omega)) (radius_anti (by omega))
      (radius_positive _).le (radius_positive _).le
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg _)).trans ?_
  apply le_of_add_le_add_right (a := 22 * tick (i+k))
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right val (tick_pos _).le).trans ?_
  rw [mul_right_comm]
  exact (interval_cost C hs fit k).1

include hs fit in
theorem visible_debit (nz : S.spectrum ≠ 0) :
    ∀ᶠ k in atTop, debit C.law i k = max 0 (reading C.law i k - reading C.law i (k+1)) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have p : 0 < size C.law i := by
    rw [size_eq C,read _ (radius_positive _)]
    exact read_pos cut nz (radius_positive _)
  filter_upwards [radius_small.eventually (gt_mem_nhds p)] with k hk
  have vis : radius k < size C.law (i+k) := by
    apply lt_of_lt_of_le hk
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_add_right i k))).2
  have eq (j : ℕ) : reading C.law i j = Real.log (tilt S.spectrum (i+j)) := by
    rw [reading,exact_diagonal C,read _ (radius_positive _),tilt]
  have diff := log_payment cut hn nz ((radius_anti (Nat.le_add_right i k)).trans fit)
  unfold SpectralBalance.reserve at diff
  rw [debit_visible C fit nz vis,excess,eq,eq,← Nat.add_assoc]
  congr 1
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg diff).trans (by ring))

#print axioms visible_debit

def book (ν : History.Law) (i d : ℕ) :=
  ∑ k ∈ Finset.range d, debit ν i k

theorem book_mono (ν : History.Law) (i : ℕ) : Monotone (book ν i) := by
  apply monotone_nat_of_le_succ
  intro d
  rw [book,book,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_left _ _)

def charge (ν : History.Law) (i d : ℕ) :=
  book ν i d - book ν i (beginAt ν i d)

theorem charge_nn (ν : History.Law) (i d : ℕ) : 0 ≤ charge ν i d :=
  sub_nonneg.mpr (book_mono ν i (bounds_start ν i d).1)

theorem sum_charge (ν : History.Law) (i d : ℕ) :
    charge ν i d = ∑ j ∈ Finset.range (d - beginAt ν i d),
      debit ν i (beginAt ν i d + j) := by
  let b := beginAt ν i d
  have e := Finset.sum_range_add (debit ν i) b (d-b)
  rw [Nat.add_sub_of_le (show b ≤ d from (bounds_start ν i d).1)] at e
  exact sub_eq_of_eq_add' e

include hs fit in
theorem measured_loss (nz : S.spectrum ≠ 0) :
    ∀ᶠ d in atTop, charge C.law i d = loss C.law i d := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (visible_debit C hs fit nz)
  filter_upwards [(far C.law i).eventually (eventually_ge_atTop N)] with d hd
  let b := beginAt C.law i d
  let f := fun j => reading C.law i (b+j)
  rw [sum_charge]
  have eq : loss C.law i d = ∑ j ∈ Finset.range (d-b), (f j - f (j+1)) := by
    rw [Finset.sum_range_sub',loss]
    unfold f
    rw [Nat.add_zero,Nat.add_sub_of_le (show b ≤ d from (bounds_start C.law i d).1)]
  rw [eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  have lt : b+j < d := by have := Finset.mem_range.mp hj; omega
  have p := (mul_pos (Nat.cast_pos.mpr (positive C.law i d)) (pow_pos (radius_positive (i+d)) 2)).trans_le
    (high_debit C hs fit (Nat.le_add_right b j) lt)
  have vis := hN (b+j) (hd.trans (Nat.le_add_right b j))
  rw [vis] at p
  unfold f
  rw [← Nat.add_assoc,vis,max_eq_right ((lt_max_iff.mp p).resolve_left (lt_irrefl _)).le]

include hs fit in
theorem charged (d : ℕ) :
    potential C.law i d ≤ 2 * charge C.law i d + 144 * allowance (i+d) := by
  let h := slots C.law i d
  let b := beginAt C.law i d
  have e : potential C.law i d = (h:ℝ) * ((h:ℝ) * radius (i+d)^2) := by
    rw [potential,population,mul_pow,sq ((↑(free C.law i d).card):ℝ),mul_assoc]
    rfl
  rw [e]
  by_cases hi : 12 ≤ h
  · have half : h ≤ 2 * (d-b) := by
      have small : h ≤ d+1 := size_le C.law i d
      unfold b beginAt
      rw [if_pos hi]
      change h ≤ 2 * (d - (d - (h+1)/2))
      omega
    have bound := Finset.sum_le_sum (s := Finset.range (d-b))
      (fun j hj => high_debit C hs fit (Nat.le_add_right b j)
        (show b+j < d from by have := Finset.mem_range.mp hj; omega))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← sum_charge] at bound
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (allowance_positive _).le)
    have half' : (h:ℝ) ≤ 2 * ((d-b:ℕ):ℝ) := by exact_mod_cast half
    refine (mul_le_mul_of_nonneg_right half' (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left bound zero_le_two
  apply le_add_of_nonneg_of_le (mul_nonneg zero_le_two (charge_nn _ _ _))
  rw [← mul_assoc,allowance]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have small : (h:ℝ) ≤ 12 := by exact_mod_cast (le_of_not_ge hi)
  exact (mul_self_le_mul_self (Nat.cast_nonneg _) small).trans (by norm_num)

#print axioms measured_loss
#print axioms charged

def sampledLoss (ν : History.Law) (i n : ℕ) :=
  loss ν i (cut ν i (n+1))

include hs fit in
theorem sparse_payment (nz : S.spectrum ≠ 0) :
    BddAbove (Set.range (costAt C.law i)) ↔ Summable (sampledLoss C.law i) := by
  let f := fun n => charge C.law i (cut C.law i (n+1))
  have tail : f =ᶠ[atTop] sampledLoss C.law i :=
    ((strict C.law i).tendsto_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (measured_loss C hs fit nz)
  rw [← summable_congr_atTop tail]
  constructor
  · intro h
    have paid := (waiting_cost_iff C hs fit).mp h
    let P := fun n => book C.law i (cut C.law i n)
    have step (n : ℕ) : f n ≤ P (n+1) - P n := by
      unfold f P charge
      rw [next]
      exact sub_le_sub_left (book_mono C.law i (separated C.law i _)) _
    apply summable_of_sum_range_le (fun n => charge_nn _ _ _)
      (c := ∑' k, debit C.law i k)
    intro k
    have u := Finset.sum_le_sum (s := Finset.range k) fun n _ => step n
    have start : P 0 = 0 := by simp [P,book,cut]
    rw [Finset.sum_range_sub,start,sub_zero] at u
    exact u.trans (paid.sum_le_tsum _ (fun _ _ => le_max_left _ _))
  intro h
  rw [exact_payment,← summable_nat_add_iff 1]
  have inj : Function.Injective (fun n => i + cut C.law i (n+1)) := by
    intro a b eq
    exact Nat.add_right_cancel ((strict C.law i).injective (Nat.add_left_cancel eq))
  refine Summable.of_nonneg_of_le (fun n => energy_nn _ _ _) (fun n => charged C hs fit _)
    ((h.mul_left 2).add ((budget_sum.comp_injective inj).mul_left 144))

theorem late_readings {B : ℝ} (bp : 0 < B)
    (lim : Tendsto (signal ν) atTop (𝓝 B)) (i : ℕ) :
    Tendsto (reading ν i) atTop (𝓝 (Real.log B)) := by
  have shifted := lim.comp (show Tendsto (fun n => i+n) atTop atTop from
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id)
  exact shifted.log bp.ne'

include hs fit in
theorem rank_vanishes {B : ℝ} (bp : 0 < B)
    (lim : Tendsto (signal C.law) atTop (𝓝 B)) :
    Tendsto (potential C.law i) atTop (𝓝 0) := by
  have nz : S.spectrum ≠ 0 := by
    intro z
    obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
    have zero : Tendsto (signal C.law) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [exact_diagonal C,read _ (radius_positive _),z]
      simp [energyRead]
    exact bp.ne (tendsto_nhds_unique zero lim)
  have u := late_readings bp lim i
  have dl : Tendsto (charge C.law i) atTop (𝓝 0) := by
    have h := (u.comp (far C.law i)).sub u
    rw [sub_self] at h
    exact h.congr' ((measured_loss C hs fit nz).mono fun _ h => h.symm)
  have al := budget_sum.tendsto_atTop_zero.comp
    (show Tendsto (fun n => i+n) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id)
  have hi := (dl.const_mul 2).add (al.const_mul 144)
  rw [mul_zero,mul_zero,add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun n => sq_nonneg _) (charged C hs fit)

#print axioms sparse_payment
#print axioms rank_vanishes

def endsAt (ν : History.Law) (i n : ℕ) := signal ν (i+cut ν i n)

def startsAt (ν : History.Law) (i n : ℕ) := signal ν (i+beginAt ν i (cut ν i n))

theorem scale_zero (ν : History.Law) (i : ℕ) :
    Tendsto (scale ν i) atTop (𝓝 0) :=
  radius_small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left (cut ν i n) i)
    (strict ν i).tendsto_atTop)

theorem ratio_of_energy (vanish : Tendsto (energy ν i) atTop (𝓝 0)) :
    Tendsto (fun n => scale ν i (n+1) / scale ν i n) atTop (𝓝 1) := by
  let x := fun n => (slots ν i (cut ν i n):ℝ) * scale ν i n
  have lim : Tendsto x atTop (𝓝 0) := by
    have h := vanish.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    rw [energy,potential,population,Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (radius_positive _).le)]
    rfl
  have h := (lim.const_add 1).inv₀ (show (1:ℝ)+0 ≠ 0 by norm_num)
  rw [add_zero,inv_one] at h
  refine h.congr fun n => ?_
  unfold x scale
  rw [next,nextCut]
  unfold radius
  push_cast
  field_simp
  ring

include hs fit in
theorem energy_of_ends {B : ℝ} (bp : 0 < B)
    (en : Tendsto (endsAt C.law i) atTop (𝓝 B))
    (st : Tendsto (startsAt C.law i) atTop (𝓝 B)) :
    Tendsto (energy C.law i) atTop (𝓝 0) := by
  have nz : S.spectrum ≠ 0 := by
    intro z
    obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
    have zero : Tendsto (endsAt C.law i) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n => ?_
      rw [endsAt,exact_diagonal C,read _ (radius_positive _),z]
      simp [energyRead]
    exact bp.ne (tendsto_nhds_unique zero en)
  have dl : Tendsto (fun n => charge C.law i (cut C.law i n)) atTop (𝓝 0) := by
    have h := (st.log bp.ne').sub (en.log bp.ne')
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [(strict C.law i).tendsto_atTop.eventually (measured_loss C hs fit nz)] with n hn
    exact hn.symm
  have al := (scale_zero C.law i).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at al
  have hi := (dl.const_mul 2).add (al.const_mul 144)
  rw [mul_zero,mul_zero,add_zero] at hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (energy_nn _ _)
    (fun n => charged C hs fit _)

include hs fit in
theorem paired_iff {B : ℝ} (bp : 0 < B) :
    UVRead S.timeRead B ↔
      Tendsto (endsAt C.law i) atTop (𝓝 B) ∧ Tendsto (startsAt C.law i) atTop (𝓝 B) := by
  constructor
  · intro lim
    have via (f : ℕ → ℕ) (h : Tendsto f atTop atTop) :
        Tendsto (fun n => signal C.law (i+f n)) atTop (𝓝 B) := by
      have h' := radius_small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left (f n) i) h)
      have rad : Tendsto (fun n => radius (i+f n)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨h',Eventually.of_forall fun _ => radius_positive _⟩
      exact (lim.comp rad).congr fun n => (exact_diagonal C _).symm
    exact ⟨via _ (strict C.law i).tendsto_atTop,via _
      ((far C.law i).comp (strict C.law i).tendsto_atTop)⟩
  rintro ⟨en,st⟩
  refine short_distance_of_scales S.timeRead ?_ ?_ (scale C.law i)
    (fun _ => radius_positive _) ?_ (scale_zero C.law i)
    (ratio_of_energy (energy_of_ends C hs fit bp en st)) ?_
  · exact fun _ ha _ _ le => (limit_order S.pair.axial hs ha le).2
  · exact fun _ hp => (limit_order S.pair.axial hs hp le_rfl).1
  · exact fun n => radius_anti (Nat.add_le_add_left ((strict C.law i) (Nat.lt_succ_self n)).le i)
  · exact en.congr fun n => exact_diagonal C _

#print axioms paired_iff

/-- Adding the exact one-step clock allowance to the log reading makes
every strict rise certify clearance of the preceding population. -/
def corrected (ν : History.Law) (i k : ℕ) :=
  signal ν (i+k) * Real.exp (10 * radius (i+k))

include hs fit in
theorem rise_clears (nz : S.spectrum ≠ 0) :
    ∀ᶠ k in atTop, corrected C.law i k < corrected C.law i (k+1) →
      free C.law i (k+1) = {k+1} := by
  obtain ⟨cu,_,_,_,read,_⟩ := S.pair.spectral
  have p (a : ℕ) : 0 < size C.law a := by
    rw [size_eq C,read _ (radius_positive _)]
    exact read_pos cu nz (radius_positive _)
  filter_upwards [radius_small.eventually (gt_mem_nhds (p i))] with k hk
  intro rise
  have vis : radius k < size C.law (i+k) := by
    apply lt_of_lt_of_le hk
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_add_right i k))).2
  have wp (j : ℕ) : 0 < zoomWeight (radius (i+j)) :=
    zoomWeight_pos (radius_positive _) ((radius_anti (Nat.le_add_right i j)).trans_lt
      (fit.trans_lt radius_lt))
  have logeq (j : ℕ) : Real.log (corrected C.law i j) =
      Real.log (zoomWeight (radius (i+j))) + Real.log (size C.law (i+j)) + 10 * radius (i+j) := by
    rw [corrected,exact_diagonal C,← size_eq C,
      Real.log_mul (mul_pos (wp j) (p _)).ne' (Real.exp_pos _).ne',
      Real.log_mul (wp j).ne' (p _).ne',Real.log_exp]
  have cp : 0 < corrected C.law i k := by
    rw [corrected,exact_diagonal C,← size_eq C]
    exact mul_pos (mul_pos (wp _) (p _)) (Real.exp_pos _)
  have jump := Real.log_lt_log cp rise
  rw [logeq,logeq,← Nat.add_assoc] at jump
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have lo : tick (i+k) * threshold (i+k) ≤ clockPrice (i+k) := by
    rw [tick_eq,threshold,mul_comm (radius _),mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',
      mul_comm]
    exact clock_lower sm
  have need := (mul_le_mul_of_nonneg_left (entry_cost sm) (tick_pos _).le).trans
    (show tick (i+k) * (threshold (i+k)+10) ≤ clockPrice (i+k) + tick (i+k)*10 by
      rw [mul_add]; exact add_le_add_left lo _)
  have hit : caught C.law i k (k+1) := by
    rw [last_edge C hs fit,observed,if_pos vis,secant,lt_div_iff₀ (tick_pos _)]
    refine ⟨le_rfl,?_⟩
    rw [mul_comm]
    refine need.trans_lt ?_
    rw [clockPrice,tick]
    rw [← sub_pos]
    exact (sub_pos.mpr jump).trans_eq (by ring)
  ext b
  rw [free_iff,Finset.mem_singleton]
  constructor
  · rintro ⟨le,unpaid⟩
    exact le_antisymm le (Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      unpaid (earlier C fit h hit)))
  rintro rfl
  refine ⟨le_rfl,?_⟩
  rintro ⟨h,lt,le,_⟩
  exact lt.not_ge le

include hs fit in
theorem rise_size (hg : g.IsSimple) (k : ℕ) :
    signal C.law (i+(k+1)) - signal C.law (i+k) ≤ 1024 * radius (i+k) := by
  let j := i+k
  have sm : radius j ≤ traceRadius := (radius_anti (Nat.le_add_right i k)).trans fit
  have eq : radius (j+1) + radius (j+1) * radius j = radius j := by
    rw [mul_comm,← tick_eq,tick,add_sub_cancel]
  have step := physical_step hg hs S.pair.axial (radius_positive j).le (radius_positive (j+1))
    (eq.trans_le sm)
  rw [eq,mul_sub] at step
  have w := zoomWeight_mono (radius_positive _) (radius_anti (Nat.le_succ j)) sm
  have u := mul_le_mul_of_nonneg_right w (limit_order S.pair.axial hs (radius_positive j) le_rfl).1
  rw [← Nat.add_assoc,exact_diagonal C,exact_diagonal C]
  exact (sub_le_sub_left u _).trans step

#print axioms rise_clears
#print axioms rise_size

open NativePisotInterface.Singular.Past.Wilson.Continuum (values)

def clearedValues (ν : History.Law) (i : ℕ) : Set ℝ :=
  {c | ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
    (∀ᶠ k in (V : Filter ℕ), free ν i (k+1) = {k+1}) ∧
    Tendsto (fun k => signal ν (i+(k+1))) (V : Filter ℕ) (𝓝 c)}

theorem corrected_limit {a : ℝ} (mem : a ∈ values ν) (i : ℕ) :
    ∃ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ atTop ∧
      Tendsto (corrected ν i) (V : Filter ℕ) (𝓝 a) := by
  obtain ⟨U,fine,lim⟩ := mem
  let V := U.map (fun k => k-i)
  have far' : (V : Filter ℕ) ≤ atTop :=
    (tendsto_sub_atTop_nat i).mono_left fine
  have same : Tendsto (fun k => signal ν (i+k)) (V : Filter ℕ) (𝓝 a) := by
    change Tendsto _ (Filter.map (fun k => k-i) (U : Filter ℕ)) _
    rw [tendsto_map'_iff]
    refine lim.congr' ?_
    filter_upwards [fine (eventually_ge_atTop i)] with k hk
    simp only [Function.comp_apply,Nat.add_sub_of_le hk]
  have rad : Tendsto (fun k => radius (i+k)) (V : Filter ℕ) (𝓝 0) :=
    radius_small.comp ((tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id).mono_left far')
  have h := same.mul (rad.const_mul 10).rexp
  rw [mul_zero,Real.exp_zero,mul_one] at h
  exact ⟨V,far',h⟩

theorem crosses {a b c : ℝ} (lo : a ∈ values ν) (hi : b ∈ values ν)
    (inside : c ∈ Set.Ioo a b) (i : ℕ) :
    ∃ᶠ k in atTop, corrected ν i k < c ∧ c ≤ corrected ν i (k+1) := by
  obtain ⟨U,fu,u⟩ := corrected_limit lo i
  obtain ⟨V,fv,v⟩ := corrected_limit hi i
  intro no
  obtain ⟨N,avoid⟩ := eventually_atTop.mp no
  obtain ⟨k,late,below⟩ := ((show ∀ᶠ k in (U : Filter ℕ), N ≤ k from
    fu (eventually_ge_atTop N)).and (u.eventually (gt_mem_nhds inside.1))).exists
  obtain ⟨r,kr,above⟩ := ((show ∀ᶠ r in (V : Filter ℕ), k ≤ r from
    fv (eventually_ge_atTop k)).and (v.eventually (lt_mem_nhds inside.2))).exists
  apply above.not_ge
  apply le_of_lt
  clear above
  induction r,kr using Nat.le_induction with
  | base => exact below
  | succ r hr ih => exact lt_of_not_ge fun h => avoid r (late.trans hr) ⟨ih,h⟩

include hs fit in
theorem interval_cleared (hg : g.IsSimple) {a b : ℝ}
    (lo : a ∈ values C.law) (hi : b ∈ values C.law) :
    Set.Ioo a b ⊆ clearedValues C.law i := by
  intro c inside
  have many := crosses lo hi inside i
  let E := {k | corrected C.law i k < c ∧ c ≤ corrected C.law i (k+1)}
  let F' := (atTop : Filter ℕ) ⊓ 𝓟 E
  have live : NeBot F' := frequently_iff_neBot.mp many
  let V := Ultrafilter.of F'
  have fine : (V : Filter ℕ) ≤ atTop := (Ultrafilter.of_le F').trans inf_le_left
  have cross : ∀ᶠ k in (V : Filter ℕ), corrected C.law i k < c ∧ c ≤ corrected C.law i (k+1) :=
    le_principal_iff.mp ((Ultrafilter.of_le F').trans inf_le_right)
  have nz : S.spectrum ≠ 0 := by
    intro z
    obtain ⟨_,_,_,_,read,_⟩ := S.pair.spectral
    have zero (j : ℕ) : corrected C.law i j = 0 := by
      rw [corrected,exact_diagonal C,read _ (radius_positive _),z]
      simp [energyRead]
    obtain ⟨k,l,h⟩ := cross.exists
    rw [zero] at l h
    exact l.not_ge h
  refine ⟨V,fine,?_,?_⟩
  · filter_upwards [cross, fine (rise_clears C hs fit nz)] with k h step
    exact step (h.1.trans_le h.2)
  have rad : Tendsto (fun k => radius (i+k)) atTop (𝓝 0) :=
    radius_small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id)
  have low := ((tendsto_const_nhds (x := c)).div
    (((rad.comp (tendsto_add_atTop_nat 1)).const_mul 10).rexp) (Real.exp_pos _).ne').mono_left fine
  have up := ((rad.const_mul 1024).const_add c).mono_left fine
  rw [mul_zero,Real.exp_zero,div_one] at low
  rw [mul_zero,add_zero] at up
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [cross] with k h
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h.2
  filter_upwards [cross] with k h
  have nn : 0 ≤ signal C.law (i+k) := by
    rw [exact_diagonal C]
    exact mul_nonneg (zoomWeight_pos (radius_positive _)
      ((radius_anti (Nat.le_add_right i k)).trans_lt (fit.trans_lt radius_lt))).le
      (limit_order S.pair.axial hs (radius_positive _) le_rfl).1
  have less : signal C.law (i+k) ≤ c :=
    (le_mul_of_one_le_right nn (Real.one_le_exp (mul_nonneg (by norm_num)
      (radius_positive (i+k)).le))).trans h.1.le
  exact (sub_le_iff_le_add'.mp (rise_size C hs fit hg k)).trans (add_le_add_left less _)

#print axioms interval_cleared

def complete (ν : History.Law) (i k : ℕ) :=
  ∀ b ≤ k, ∀ r, k+1 ≤ b+r → (ATG.geometry ν i b).capacity r = 1

theorem complete_iff :
    complete ν i k ↔ free ν i (k+1) = {k+1} := by
  constructor
  · intro all
    ext b
    rw [free_iff,Finset.mem_singleton]
    constructor
    · rintro ⟨le,no⟩
      by_contra ne
      have earlier : b ≤ k := by omega
      have det := ((ATG.geometry ν i k).det_capacity_eq_zero_iff 1).mpr
        ⟨b,(ATG.surviving ν i k 1 b).mpr ⟨earlier,no⟩⟩
      rw [all k le_rfl 1 le_rfl,Matrix.det_one] at det
      exact one_ne_zero det
    rintro rfl
    refine ⟨le_rfl,?_⟩
    rintro ⟨j,lt,le,_⟩
    exact lt.not_ge le
  intro cleared b hb r hr
  refine ATG.paid_identity ν i b r ?_ r le_rfl
  intro zero
  obtain ⟨j,live⟩ := ((ATG.geometry ν i b).det_capacity_eq_zero_iff r).mp zero
  obtain ⟨le,unpaid⟩ := (ATG.surviving ν i b r j).mp live
  have old := le.trans hb
  have mem : j ∈ free ν i (k+1) := free_iff.mpr
    ⟨Nat.le_succ_of_le old,fun h => unpaid (ReCut.carry hr h)⟩
  rw [cleared,Finset.mem_singleton] at mem
  omega

open NativePisotInterface.Singular.Past.Wilson.Continuum
  (calibration_iff countable_iff)

theorem cleared_subset : clearedValues ν i ⊆ values ν := by
  rintro c ⟨V,fine,_,lim⟩
  let f := fun k => i+(k+1)
  have far' : Tendsto f atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left (k+1) i) (tendsto_add_atTop_nat 1)
  refine ⟨V.map f,far'.mono_left fine,?_⟩
  change Tendsto _ (Filter.map f (V : Filter ℕ)) _
  exact tendsto_map'_iff.mpr lim

include hs fit in
theorem cleared_countable (hg : g.IsSimple) :
    (clearedValues C.law i).Countable ↔ (values C.law).Countable := by
  refine ⟨fun all => ?_,fun all => all.mono cleared_subset⟩
  apply Set.Subsingleton.countable
  intro a ha b hb
  exact le_antisymm
    (Cardinal.Real.Ioo_countable_iff.mp (all.mono (interval_cleared C hs fit hg hb ha)))
    (Cardinal.Real.Ioo_countable_iff.mp (all.mono (interval_cleared C hs fit hg ha hb)))

include hs fit in
theorem trace_iff (hg : g.IsSimple) :
    (∃! c, S.Calibrated c) ↔
      (clearedValues C.law i).Countable ∧ ¬ UVRead S.timeRead 0 := by
  rw [cleared_countable C hs fit hg,calibration_iff C hg hs]
  refine and_congr_right fun small => ?_
  obtain ⟨b,mem,lim⟩ := (countable_iff C hg hs).mp small
  constructor
  · rintro ⟨x,⟨V,fine,hit⟩,xp⟩ zero
    exact xp.ne' (tendsto_nhds_unique hit (((diagonal_law C hg hs 0).mpr zero).mono_left fine))
  intro nz
  have bp : 0 < b := lt_of_le_of_ne mem.1 (fun eq =>
    nz ((diagonal_law C hg hs 0).mp (eq.symm ▸ lim)))
  exact ⟨b,⟨Ultrafilter.of atTop,Ultrafilter.of_le _,lim.mono_left (Ultrafilter.of_le _)⟩,bp⟩

#print axioms complete_iff
#print axioms trace_iff

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.RankOrbit
