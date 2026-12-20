import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingAssembly

/-! # Removing actual Wilson survivors

The geometric match and the measured first passage have different
predicates. The latter removes an entry from the next cut, as required
by the parent argument in PisotSpec.UnmatchedDecay.unmatched_small.
-/

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance

namespace Waiting
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows} {i : ℕ}

namespace Survivor
open ReCut
variable {ν : History.Law} {k j : ℕ}

/-- In the two-grid comparison the descendant excluded from the next
unmatched set must be an actual first passage. -/
theorem exit_at (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    j ∈ exits C.law i k ↔ j ∈ free C.law i k ∧
      threshold (i+j+1) < observed C.law i k := by
  rw [exits_iff,free_iff,last_edge C hs fit]
  tauto

theorem erase_actual (ν : History.Law) (i k : ℕ) :
    free ν i (k+1) = insert (k+1) (free ν i k \ exits ν i k) := by
  ext j
  rw [Finset.mem_insert,Finset.mem_sdiff,exits_iff,free_iff,free_iff]
  constructor
  · rintro ⟨le,no⟩
    rcases le.eq_or_lt with eq|lt
    · exact Or.inl eq
    · exact Or.inr ⟨⟨Nat.le_of_lt_succ lt,fun hit => no (carry (Nat.le_succ k) hit)⟩,
        fun pair => no pair.2⟩
  · rintro (rfl|⟨⟨le,old⟩,no⟩)
    · refine ⟨le_rfl,?_⟩
      rintro ⟨h,hk,jh,_⟩
      omega
    · exact ⟨le.trans (Nat.le_succ k),fun hit => no ⟨old,hit⟩⟩

/-- Sum the measured price of the erased entries over all cuts.
An address can own an exit only once. -/
def released (ν : History.Law) (i k : ℕ) :=
  ∑ _j ∈ exits ν i k, tick (i+k)

theorem release_budget (ν : History.Law) (i K : ℕ) :
    (∑ k ∈ Finset.range K, released ν i k) ≤ radius i - radius (i+K) := by
  let L := Finset.range K
  have apart : Set.PairwiseDisjoint (↑L : Set ℕ) (exits ν i) := by
    intro x _ y _ ne
    exact disjoint_exits ν i ne
  have sub : L.biUnion (exits ν i) ⊆ L := by
    intro j h
    obtain ⟨k,hk,hj⟩ := Finset.mem_biUnion.mp h
    have le := (free_iff.mp (Finset.mem_sdiff.mp hj).1).1
    exact Finset.mem_range.mpr (le.trans_lt (Finset.mem_range.mp hk))
  have mono : Antitone tick := by
    intro x y le
    rw [tick_eq,tick_eq]
    exact mul_le_mul (radius_anti le) (radius_anti (Nat.succ_le_succ le))
      (radius_positive _).le (radius_positive _).le
  calc
    _ ≤ ∑ k ∈ L, ∑ j ∈ exits ν i k, tick (i+j) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro j hj
      exact mono (Nat.add_le_add_left (free_iff.mp (Finset.mem_sdiff.mp hj).1).1 i)
    _ = ∑ j ∈ L.biUnion (exits ν i), tick (i+j) := (Finset.sum_biUnion apart).symm
    _ ≤ ∑ j ∈ L, tick (i+j) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (tick_pos _).le)
    _ = _ := by
      simpa [L,tick,Nat.add_assoc] using Finset.sum_range_sub' (fun j => radius (i+j)) K

theorem released_sum (ν : History.Law) (i : ℕ) :
    Summable (released ν i) ∧ (∑' k, released ν i k) ≤ radius i := by
  have upper (K) := (release_budget ν i K).trans (sub_le_self _ (radius_positive _).le)
  have pay := summable_of_sum_range_le
    (fun k => show 0 ≤ released ν i k from Finset.sum_nonneg fun _ _ => (tick_pos _).le) upper
  exact ⟨pay,le_of_tendsto pay.hasSum.tendsto_sum_nat (Eventually.of_forall upper)⟩

/- Physical duration is attached at birth. It stops at the unique exit
or at radius zero if no matching edge is ever reached. -/
open scoped Classical in
def interval (ν : History.Law) (i j k : ℕ) :=
  if j ∈ free ν i k then tick (i+k) else 0

theorem interval_nn (ν : History.Law) (i j k : ℕ) : 0 ≤ interval ν i j k := by
  unfold interval
  split
  · exact (tick_pos _).le
  · exact le_rfl

def duration (ν : History.Law) (i j : ℕ) := ∑' k, interval ν i j k

theorem row_sum (ν : History.Law) (i k : ℕ) :
    HasSum (fun j => interval ν i j k) (tick (i+k)*count ν i k) := by
  classical
  have zero (j) (hj : j ∉ free ν i k) : interval ν i j k = 0 := by simp [interval,hj]
  have eq : (∑ j ∈ free ν i k, interval ν i j k) = tick (i+k)*count ν i k := by
    rw [Finset.sum_congr rfl (show ∀ j ∈ free ν i k, interval ν i j k = tick (i+k)
      from fun j h => by simp [interval,h]),population,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [← eq]
  exact hasSum_sum_of_ne_finset_zero zero

theorem column (ν : History.Law) (i j : ℕ) : Summable (interval ν i j) := by
  apply Summable.of_nonneg_of_le (interval_nn ν i j) _ (ticks_sum i)
  intro k
  unfold interval
  split
  · exact le_rfl
  · exact (tick_pos _).le

theorem swap (ν : History.Law) (i : ℕ) :
    Summable (fun k => tick (i+k)*count ν i k) ↔ Summable (duration ν i) := by
  let f : ℕ × ℕ → ℝ := fun z => interval ν i z.1 z.2
  have nn : 0 ≤ f := fun z => interval_nn ν i _ _
  have cols : Summable f ↔ Summable (duration ν i) :=
    (summable_prod_of_nonneg nn).trans (and_iff_right (column ν i))
  let e := Equiv.prodComm ℕ ℕ
  have rows : Summable (f ∘ e) ↔ Summable (fun k => tick (i+k)*count ν i k) := by
    rw [summable_prod_of_nonneg (show 0 ≤ f ∘ e from fun z => nn (e z))]
    rw [and_iff_right (show ∀ k, Summable fun j => (f ∘ e) (k,j) from
      fun k => (row_sum ν i k).summable)]
    exact iff_of_eq (congrArg Summable (funext fun k => (row_sum ν i k).tsum_eq))
  exact rows.symm.trans (e.summable_iff.trans cols)

theorem duration_exit (h : j ∈ exits ν i k) :
    duration ν i j = radius (i+j) - radius (i+k+1) := by
  classical
  have le := (free_iff.mp (Finset.mem_sdiff.mp h).1).1
  obtain ⟨before,after⟩ := exits_iff.mp h
  have f (n : ℕ) : j ∈ free ν i n ↔ j ≤ n ∧ n < k+1 := by
    rw [free_iff]
    constructor
    · rintro ⟨jn,no⟩
      exact ⟨jn,lt_of_not_ge (fun ge => no (carry ge after))⟩
    · rintro ⟨jn,nk⟩
      exact ⟨jn,fun hit => before (carry (Nat.le_of_lt_succ nk) hit)⟩
  unfold duration
  rw [tsum_eq_sum (s := Finset.Ico j (k+1)) (fun n hn => by
    simp only [Finset.mem_Ico] at hn
    exact if_neg (mt (f n).mp hn))]
  rw [Finset.sum_congr rfl (show ∀ n ∈ Finset.Ico j (k+1), interval ν i j n = tick (i+n)
    from fun n hn => by rw [interval,if_pos ((f n).mpr (Finset.mem_Ico.mp hn))])]
  have tel (t : ℕ) : (∑ n ∈ Finset.range t, tick (i+n)) = radius i - radius (i+t) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun n => radius (i+n)) t
  rw [Finset.sum_Ico_eq_sub _ (show j ≤ k+1 by omega),tel,tel,← Nat.add_assoc]
  ring

theorem duration_unpaid (no : ∀ k, ¬ caught ν i j k) :
    duration ν i j = radius (i+j) := by
  classical
  have tel (t : ℕ) : (∑ n ∈ Finset.range t, tick (i+j+n)) =
      radius (i+j)-radius (i+j+t) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun n => radius (i+j+n)) t
  have lim : Tendsto (fun t => radius (i+j+t)) atTop (𝓝 0) :=
    radius_small.comp (tendsto_atTop_mono (fun t => Nat.le_add_left t (i+j)) tendsto_id)
  have h := lim.const_sub (radius (i+j))
  rw [sub_zero] at h
  have huge : HasSum (interval ν i j) (radius (i+j)) := by
    rw [← hasSum_nat_add_iff' j]
    have zero : ∑ k ∈ Finset.range j, interval ν i j k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact if_neg (fun e => (Finset.mem_range.mp hk).not_ge (free_iff.mp e).1)
    rw [zero,sub_zero,hasSum_iff_tendsto_nat_of_nonneg (fun k => interval_nn ν i j _)]
    apply h.congr
    intro K
    rw [← tel K]
    apply Finset.sum_congr rfl
    intro k _
    have mem : j ∈ free ν i (k+j) := free_iff.mpr ⟨by omega,no _⟩
    rw [interval,if_pos mem,show i+j+k = i+(k+j) by omega]
  exact huge.tsum_eq

theorem every_exit (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (pay : Summable (duration C.law i)) (j : ℕ) :
    ∃ k, j ∈ exits C.law i k := by
  by_contra! absent
  have missed (n : ℕ) (le : j ≤ n) (k : ℕ) : ¬ caught C.law i n k := by
    intro hit
    have nk : n ≤ k := by obtain ⟨h,hk,nh,_⟩ := hit; omega
    have large : caught C.law i n (n+(k-n)) := by rwa [Nat.add_sub_of_le nk]
    obtain ⟨b,⟨_,before,after⟩,_⟩ := owner (earlier C fit le large)
    exact absent b (exits_iff.mpr ⟨before,after⟩)
  have tail := (summable_nat_add_iff j).mpr pay
  have eq : (fun k => duration C.law i (k+j)) =
      (fun k => ((↑(k+(i+j+1):ℕ):ℝ))⁻¹) := by
    funext k
    rw [duration_unpaid (missed _ (Nat.le_add_left j k)),radius]
    push_cast
    ring_nf
  rw [eq] at tail
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) (i+j+1)).mp tail)

/-- Each exiting mark pays the part of its waiting interval strictly
before the final edge. The final edges already have a joint budget. -/
def waitingBefore (ν : History.Law) (i k : ℕ) :=
  ∑ j ∈ exits ν i k, (radius (i+j) - radius (i+k))

theorem before_nn (ν : History.Law) (i k : ℕ) : 0 ≤ waitingBefore ν i k := by
  apply Finset.sum_nonneg
  intro j hj
  have le := (free_iff.mp (Finset.mem_sdiff.mp hj).1).1
  exact sub_nonneg.mpr (radius_anti (Nat.add_le_add_left le i))

theorem exit_block (ν : History.Law) (i k : ℕ) :
    (∑ j ∈ exits ν i k, duration ν i j) = waitingBefore ν i k + released ν i k := by
  unfold waitingBefore released
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [duration_exit hj,tick]
  ring

theorem by_owner (all : ∀ j, ∃ k, j ∈ exits ν i k) :
    Summable (duration ν i) ↔ Summable (waitingBefore ν i) := by
  classical
  let f : ℕ × ℕ → ℝ := fun z => if z.1 ∈ exits ν i z.2 then duration ν i z.1 else 0
  have nn : 0 ≤ f := by
    intro z
    change 0 ≤ if z.1 ∈ exits ν i z.2 then duration ν i z.1 else 0
    split
    · exact tsum_nonneg (interval_nn _ _ _)
    · exact le_rfl
  have first (j : ℕ) : HasSum (fun k => f (j,k)) (duration ν i j) := by
    obtain ⟨k,hk⟩ := all j
    have z (l : ℕ) (hl : l ∉ ({k} : Finset ℕ)) : f (j,l) = 0 := by
      have ne : l ≠ k := by simpa using hl
      exact if_neg (fun h => Finset.disjoint_left.mp (disjoint_exits ν i ne) h hk)
    have e : (∑ l ∈ ({k} : Finset ℕ), f (j,l)) = duration ν i j := by simp [f,hk]
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero z
  have second (k : ℕ) :
      HasSum (fun j => f (j,k)) (waitingBefore ν i k + released ν i k) := by
    have e : ∑ j ∈ exits ν i k, f (j,k) = waitingBefore ν i k + released ν i k := by
      rw [← exit_block]
      exact Finset.sum_congr rfl fun j hj => if_pos hj
    rw [← e]
    exact hasSum_sum_of_ne_finset_zero (fun j hj => if_neg hj)
  have cols : Summable f ↔ Summable (duration ν i) := by
    rw [summable_prod_of_nonneg nn,and_iff_right (fun j => (first j).summable)]
    exact iff_of_eq (congrArg Summable (funext fun j => (first j).tsum_eq))
  let e := Equiv.prodComm ℕ ℕ
  have rows : Summable (f ∘ e) ↔
      Summable (fun k => waitingBefore ν i k + released ν i k) := by
    rw [summable_prod_of_nonneg (show 0 ≤ f ∘ e from fun z => nn (e z))]
    rw [and_iff_right (show ∀ k, Summable fun j => (f ∘ e) (k,j) from
      fun k => (second k).summable)]
    exact iff_of_eq (congrArg Summable (funext fun k => (second k).tsum_eq))
  rw [← cols,← e.summable_iff,rows]
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub (released_sum ν i).1
  · exact fun h => h.add (released_sum ν i).1

theorem full_loss (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    Summable (fun k => tick (i+k)*count C.law i k) ↔
      (∀ j, ∃ k, j ∈ exits C.law i k) ∧ Summable (waitingBefore C.law i) := by
  rw [swap]
  constructor
  · intro h
    have all := every_exit C fit h
    exact ⟨all,(by_owner all).mp h⟩
  · exact fun h => (by_owner h.1).mpr h.2

/-- The real matching depth is the first strict spectral crossing.
Unbounded tilted mean suffices even if the total spectral mass is finite. -/
theorem spectral_access (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    (∀ j, ∃ k, j ∈ exits C.law i k) ↔
      Tendsto (speed S.spectrum) atTop atTop := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have idn (b : ℕ) : size C.law b = energyRead S.spectrum (radius b) := by
    rw [size_eq C,read _ (radius_positive _)]
  have mono := monotone_speed cut hn
  constructor
  · intro hits
    apply tendsto_atTop.2
    intro b
    obtain ⟨j,large⟩ := exists_nat_gt b
    obtain ⟨k,hk⟩ := hits j
    obtain ⟨_,hit⟩ := exits_iff.mp hk
    obtain ⟨h,hk',jh,lo,pay⟩ := hit
    rw [idn] at lo
    have nz : S.spectrum ≠ 0 := by
      intro z
      rw [z,energyRead,integral_zero_measure] at lo
      exact (radius_positive _).not_gt lo
    rw [idn,idn] at pay
    have gp := read_pos cut nz (radius_positive (i+h))
    have lp := Real.log_le_log (mul_pos (Real.exp_pos _) gp) pay.le
    rw [Real.log_mul (Real.exp_pos _).ne' gp.ne',Real.log_exp] at lp
    have up : threshold (i+j+1) ≤ speed S.spectrum (i+h+1) := by
      apply le_of_mul_le_mul_right _ (tick_pos (i+h))
      unfold tick speed at *
      linarith only [lp,tangent cut hn nz (radius_positive (i+h+1)) (radius_positive (i+h))]
    have span := (threshold_span fit (show i ≤ i+j+1 by omega)).1
    push_cast at span
    have lt : b ≤ threshold (i+j+1) := by
      linarith only [span,large,threshold_positive fit,Nat.cast_nonneg (α := ℝ) j]
    exact (eventually_ge_atTop (i+h+1)).mono fun n h => lt.trans (up.trans (mono h))
  · intro growth
    have nz : S.spectrum ≠ 0 := by
      intro z
      obtain ⟨k,hi⟩ := (growth.eventually_gt_atTop 0).exists
      simp [z,speed,mean,energyRead] at hi
    intro j
    have p : 0 < size C.law i := by rw [idn]; exact read_pos cut nz (radius_positive _)
    obtain ⟨k,hi,vis,jk⟩ := ((growth.eventually_gt_atTop (threshold (i+j+1))).and
      ((radius_small.eventually (gt_mem_nhds p)).and (eventually_ge_atTop j))).exists
    have floor : radius k < size C.law (i+k) := by
      refine lt_of_lt_of_le vis ?_
      rw [size_eq C,size_eq C]
      exact (limit_order S.pair.axial hs (radius_positive _)
        (radius_anti (Nat.le_add_right i k))).2
    have step : speed S.spectrum (i+k) ≤ secant C.law (i+k) := by
      rw [secant,idn,idn,le_div_iff₀ (tick_pos _),mul_comm]
      exact tangent cut hn nz (radius_positive _) (radius_positive _)
    have hit : caught C.law i j (k+1) := by
      rw [last_edge C hs fit,observed,if_pos floor]
      exact ⟨jk,hi.trans_le ((mono (Nat.le_add_left k i)).trans step)⟩
    obtain ⟨h,⟨_,before,after⟩,_⟩ := owner hit
    exact ⟨h,exits_iff.mpr ⟨before,after⟩⟩

theorem native_payment (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (Tendsto (speed S.spectrum) atTop atTop ∧ Summable (waitingBefore C.law i)) ↔
      Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  rw [← spectral_access C hs fit,← full_loss C fit]
  constructor
  · intro h
    have paid : BddAbove (Set.range (costAt C.law i)) := by
      refine ⟨∑' k, tick (i+k)*count C.law i k,?_⟩
      rintro _ ⟨K,rfl⟩
      exact h.sum_le_tsum (Finset.range K) (fun k _ =>
        mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1))
    exact (Transport.adaptive_complete hg hs C fit).mp ((Transport.adaptive_iff C fit).mp paid)
  · exact fun h => h.1


/-- The information lost by forgetting the Wilson realization:
every nonnegative sequence is the diagonal of a cube law.
No such assertion is made for Record. -/
theorem arbitrary_diagonal (f : ℕ → ℝ) (pos : ∀ n, 0 ≤ f n) :
    ∃ μ : History.Law, size μ = f := by
  let v := fun n => History.budget n * f (n/2) / (1+f (n/2))
  have nn (n) : 0 ≤ v n := div_nonneg
    (mul_nonneg (History.budget_pos _).le (pos _)) (add_nonneg zero_le_one (pos _))
  have lt (n) : v n < History.budget n := by
    apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (pos (n/2)))).mpr
    linarith only [History.budget_pos n]
  let x : History.Cube := fun n => ⟨Real.sqrt (v n), by
    have cap : History.budget n ≤ 1 := by
      unfold History.budget
      linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)]
    exact ⟨(by linarith [Real.sqrt_nonneg (v n)]),Real.sqrt_le_one.mpr ((lt n).le.trans cap)⟩⟩
  let μ : History.Law := ⟨Measure.dirac x, inferInstance⟩
  have entry (n) : History.entry μ n n = v n := by
    unfold History.entry
    change (∫ y, History.product n n y ∂Measure.dirac x) = _
    rw [integral_dirac]
    change Real.sqrt (v n)*Real.sqrt (v n) = _
    rw [← sq,Real.sq_sqrt (nn n)]
  refine ⟨μ,?_⟩
  funext j
  let n := 2*j+1
  have diag : size μ j = History.decode μ n n := by
    apply Complex.ofReal_injective
    have h := coordinate_inner μ n n
    rw [inner_self_eq_norm_sq_to_K] at h
    rw [size,Complex.ofReal_pow]
    exact h
  have id : n/2=j := by unfold n; omega
  rw [diag,History.decode,History.slack,entry,← sq,Real.sq_sqrt (sub_nonneg.mpr (lt n).le)]
  apply (div_eq_iff (sub_pos.mpr (lt n)).ne').mpr
  unfold v
  rw [id]
  have pp := add_pos_of_pos_of_nonneg zero_lt_one (pos j)
  field_simp
  ring

theorem no_access_of_bounded_slope (fit : radius i ≤ traceRadius) {B : ℝ}
    (lim : ∀ k, size ν (i+k+1) ≤ Real.exp (B*tick (i+k)) * size ν (i+k)) :
    ¬ Summable (fun k => tick (i+k)*count ν i k) := by
  obtain ⟨b,big⟩ := exists_nat_gt B
  have slow (j : ℕ) (bj : b ≤ j) (k : ℕ) : ¬ caught ν i j k := by
    rintro ⟨h,_,_,vis,pay⟩
    have hi := (threshold_span fit (show i ≤ i+j+1 by omega)).1
    push_cast at hi
    have l : (b:ℝ) ≤ j := by exact_mod_cast bj
    have t : B ≤ threshold (i+j+1) := by
      linarith only [l,big,threshold_positive fit,hi,Nat.cast_nonneg (α := ℝ) j]
    exact pay.not_ge ((lim h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right t (tick_pos _).le))
      ((radius_positive _).trans vis).le))
  intro h
  have tail := (summable_nat_add_iff b).mpr ((swap ν i).mp h)
  have eq : (fun k => duration ν i (k+b)) =
      (fun k => ((↑(k+(i+b+1):ℕ):ℝ))⁻¹) := by
    funext k
    rw [duration_unpaid (slow _ (Nat.le_add_left b k)),radius]
    push_cast
    ring_nf
  rw [eq] at tail
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) (i+b+1)).mp tail)

open PisotSpec PisotSpec.ResetBranching in
/-- Common descendants at every address, even with a single common
depth over all horizons, do not force Wilson payment without the
relation between the addresses and the native dynamics. The assertion
quantifies over abstract laws only. -/
theorem geometric_separation {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (hn : 2 ≤ n) (pisot : PisotSpec.IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ) {x y : Fin n} (ne : x ≠ y)
    (fit : radius i ≤ traceRadius) :
    ∃ d, (∀ k j, ∃ T, Below σ d (y,ReturnPair.site x y k j) T ∧
      Below σ d (x,ReturnPair.site x y k j) T) ∧
      ∀ E : ℝ, 0 < E → ∃ μ : History.Law,
        (∀ j, size μ j = Real.exp (-radius j * E)) ∧
        (∀ K, TileChains.Slow σ β (ReturnPair.sheet x y μ i K)) ∧
        ¬ Summable (fun k => tick (i+k)*count μ i k) := by
  obtain ⟨d,A,common⟩ := ReturnPair.all_sites hn pisot irr lengths ne
  refine ⟨d,fun k j => ?_,fun E _ => ?_⟩
  · obtain ⟨T,_,l,r⟩ := common k j
    exact ⟨T,l,r⟩
  · obtain ⟨μ,hμ⟩ := arbitrary_diagonal (fun j => Real.exp (-radius j * E))
      (fun _ => (Real.exp_pos _).le)
    refine ⟨μ,fun j => congrFun hμ j,ReturnPair.sheet_slow hn pisot irr lengths x y μ i,
      no_access_of_bounded_slope (ν := μ) (B := E) fit ?_⟩
    intro k
    rw [hμ,← Real.exp_add,tick]
    exact le_of_eq (congrArg Real.exp (by ring))

/-- Exact spectral criterion for eventual removal. The first moment is
that of the original energy measure before exponential tilting. -/
theorem speed_iff (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0) :
    Tendsto (speed ρ) atTop atTop ↔ ¬ Integrable (fun E : ℝ => E) ρ := by
  have pos : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  by_cases z : ρ = 0
  · subst ρ
    simp only [integrable_zero_measure,not_true,iff_false]
    intro growth
    obtain ⟨k,h⟩ := (growth.eventually_gt_atTop 0).exists
    simp [speed,mean,energyRead] at h
  have p (k) := read_pos cut z (radius_positive k)
  constructor
  · intro growth fin
    let B := ∫ E : ℝ, E ∂ρ
    obtain ⟨k,h⟩ := (growth.eventually_gt_atTop (B / energyRead ρ (radius 0))).exists
    have lo : energyRead ρ (radius 0) ≤ energyRead ρ (radius k) := by
      apply integral_mono_ae (energyRead_integrable cut (radius_positive 0))
        (energyRead_integrable cut (radius_positive k))
      filter_upwards [pos] with E hp
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (radius_anti (Nat.zero_le k))) hp)
    have hi : first ρ (radius k) ≤ B := by
      apply integral_mono_ae (first_integrable cut hn (radius_positive k)) fin
      filter_upwards [pos] with E hp
      exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (radius_positive _).le) hp))
    exact h.not_ge ((div_le_div_of_nonneg_right hi (p k).le).trans
      (div_le_div_of_nonneg_left (integral_nonneg_of_ae pos) (p 0) lo))
  · intro inf
    apply (monotone_speed cut hn).tendsto_atTop_atTop
    intro b
    by_contra! small
    have bp : 0 < b := (mean_nonnegative hn _).trans_lt (small 0)
    let M := Real.exp (Real.log (energyRead ρ (radius 0)) + b)
    have upper (k) : energyRead ρ (radius k) ≤ M := by
      apply (Real.log_le_iff_le_exp (p k)).mp
      have a := tangent cut hn z (radius_positive k) (radius_positive 0)
      have h := mul_nonneg (radius_positive k).le (mean_nonnegative hn (radius k))
      have u := small k
      unfold speed at u
      rw [show radius 0 = 1 by norm_num [radius]] at a ⊢
      linarith only [a,h,u]
    let f := fun (k : ℕ) (E : ℝ) => E * Real.exp (-radius k * E)
    have fi (k) : Integrable (f k) ρ := first_integrable cut hn (radius_positive k)
    have cap (k) : ∫⁻ E, ‖f k E‖ₑ ∂ρ ≤ ENNReal.ofReal (b*M) := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (fi k)]
      apply ENNReal.ofReal_le_ofReal
      have eq : ∫ E, ‖f k E‖ ∂ρ = first ρ (radius k) := by
        apply integral_congr_ae
        filter_upwards [pos] with E hp
        exact (Real.norm_of_nonneg (mul_nonneg hp (Real.exp_pos _).le))
      rw [eq]
      exact ((div_lt_iff₀ (p k)).mp (small k)).le.trans
        (mul_le_mul_of_nonneg_left (upper k) bp.le)
    apply inf
    apply integrable_of_tendsto (G := f) _ (fun k => (fi k).aestronglyMeasurable)
    · apply ne_of_lt
      apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := b*M))
      refine liminf_le_of_le (h := ?_)
      intro c hc
      obtain ⟨k,hk⟩ := hc.exists
      exact hk.trans (cap k)
    · filter_upwards with E
      simpa [f] using ((radius_small.neg.mul_const E).rexp.const_mul E)


/-- All births are included. This is the physical criterion on one
record, without a matching deadline or a preassigned clock rate. -/
theorem spectral_payment (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (¬ Integrable (fun E : ℝ => E) S.spectrum ∧ Summable (waitingBefore C.law i)) ↔
      Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  obtain ⟨cut,hn,_⟩ := S.pair.spectral
  rw [← speed_iff cut hn]
  exact native_payment hg hs C fit

theorem price_iff (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (∃ B : ℝ, ∀ K : ℕ, ∀ L : List (ℕ × ℕ), Waiting.Ordered L →
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2) → Transport.totalPrice i L ≤ B) ↔
    (¬ Integrable (fun E : ℝ => E) S.spectrum ∧ Summable (waitingBefore C.law i)) :=
  (Transport.adaptive_complete hg hs C fit).trans (spectral_payment hg hs C fit).symm

end Survivor
end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
