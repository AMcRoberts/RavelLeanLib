import research.CausalCylinderMarks

/-! First returns determined before testing any Wilson crossing. -/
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

open PisotSpec.AdelicSadic
open Foundations.Substitutions.YangMills.Spectral.JointVacuum
variable {d : ℕ} [NeZero d] {E : Family d} (seq : ℕ → E.ι) (hd : 2 ≤ d) (axis : Fin d)
local notation "C" => canonicalCtx E

open Survivor

/-- A schedule on one phase and its own decoded past. The selection is
independent of every gauge observable and of the Wilson volume order. -/
structure ReturnClock (y : (canonicalCtx E).GroupSpace) (i : ℕ) where
  depth : ℕ → ℕ
  order : Monotone depth
  deep : Tendsto depth atTop atTop
  visit : ℕ → ℕ
  later : ∀ j, j < visit j
  first : ∀ j t, visit j ≤ t ↔ ∃ n, j < n ∧ n ≤ t ∧
    y ∈ returnsAt axis (core seq hd axis ((C).decode seq hd axis rfl y) (depth j)) n
  paid : Summable (fun j => tick (i+j) * ((visit j - j : ℕ) : ℝ))

theorem native_clock (i : ℕ) :
    ∀ᵐ y ∂(C).haar, Nonempty (ReturnClock seq hd axis y i) := by
  filter_upwards [core_live seq hd axis] with y inside
  let w := (C).decode seq hd axis rfl y
  choose L visits using fun n => return_span axis (core_open seq hd axis w n) ⟨y,inside n⟩
  let q := fun j => resolution L (i+j)
  let hit := fun j n : ℕ => j < n ∧ y ∈ returnsAt axis (core seq hd axis w (q j)) n
  have exists_hit (j : ℕ) : ∃ n, hit j n := by
    obtain ⟨n,le,_,h⟩ := visits (q j) y (j+1)
    exact ⟨n,le,h⟩
  let f := fun j => Nat.find (exists_hit j)
  refine ⟨⟨q,(resolution_order L).comp (monotone_const.add monotone_id),
    (resolution_grows L).comp (tendsto_atTop_mono (fun j => Nat.le_add_left j i) tendsto_id),
    f,fun j => (Nat.find_spec (exists_hit j)).1,?_,?_⟩⟩
  · intro j t
    constructor
    · intro le
      have h := Nat.find_spec (exists_hit j)
      exact ⟨f j,h.1,le,h.2⟩
    · rintro ⟨n,lt,le,h⟩
      exact (Nat.find_min' (exists_hit j) ⟨lt,h⟩).trans le
  · apply Summable.of_nonneg_of_le (fun j => mul_nonneg (tick_pos _).le
      (Nat.cast_nonneg _)) _ ((ticks_sum i).add (resolution_sum L i))
    intro j
    obtain ⟨n,le,up,h⟩ := visits (q j) y (j+1)
    have fn : f j ≤ n := Nat.find_min' (exists_hit j) ⟨le,h⟩
    have b : f j - j ≤ 1 + L (q j) := by omega
    rw [show tick (i+j) + tick (i+j) * (L (resolution L (i+j)) : ℝ) = tick (i+j) * (1 + (L (q j) : ℝ)) by rw [mul_add,mul_one]]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (tick_pos _).le

def untilReturn (ν : History.Law) (i : ℕ) (f : ℕ → ℕ) (j k : ℕ) :=
  if k < f j then interval ν i j k else 0

def afterReturn (ν : History.Law) (i : ℕ) (f : ℕ → ℕ) (j k : ℕ) :=
  if f j ≤ k then interval ν i j k else 0

theorem early_total (ν : History.Law) (i : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (∑' k, untilReturn ν i f j k) ≤ tick (i+j) * ((f j - j : ℕ) : ℝ) := by
  have away (k : ℕ) (out : k ∉ Finset.Ico j (f j)) : untilReturn ν i f j k = 0 := by
    unfold untilReturn interval
    split
    · next h => exact if_neg (fun mem => out (Finset.mem_Ico.mpr ⟨(free_iff.mp mem).1,h⟩))
    · rfl
  rw [tsum_eq_sum away]
  calc
    _ ≤ ∑ _k ∈ Finset.Ico j (f j), tick (i+j) := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨le,lt⟩ := Finset.mem_Ico.mp hk
      rw [untilReturn,if_pos lt,interval]
      split
      · rw [tick_eq,tick_eq]
        have ij := Nat.add_le_add_left le i
        exact mul_le_mul (radius_anti ij) (radius_anti (Nat.succ_le_succ ij))
          (radius_positive _).le (radius_positive _).le
      exact (tick_pos _).le
    _ = _ := by rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]


theorem early_nn (ν : History.Law) (i : ℕ) (f : ℕ → ℕ) (j k : ℕ) :
    0 ≤ untilReturn ν i f j k := by
  unfold untilReturn
  split
  · exact interval_nn _ _ _ _
  exact le_rfl

theorem early_finite (ν : History.Law) (i : ℕ) (f : ℕ → ℕ)
    (paid : Summable (fun j => tick (i+j) * ((f j - j : ℕ) : ℝ))) :
    Summable (fun j => ∑' k, untilReturn ν i f j k) :=
  Summable.of_nonneg_of_le (fun j => tsum_nonneg (early_nn ν i f j))
    (early_total ν i f) paid

theorem duration_partition (ν : History.Law) (i : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    Survivor.duration ν i j = (∑' k, untilReturn ν i f j k) + ∑' k, afterReturn ν i f j k := by
  have early : Summable (untilReturn ν i f j) := by
    refine Summable.of_nonneg_of_le (early_nn ν i f j) (fun k => ?_) (column ν i j)
    unfold untilReturn
    split
    · exact le_rfl
    exact interval_nn _ _ _ _
  have eq : afterReturn ν i f j = interval ν i j - untilReturn ν i f j := by
    funext k
    rw [Pi.sub_apply,afterReturn,untilReturn]
    by_cases h : f j ≤ k
    · rw [if_pos h,if_neg (not_lt.mpr h),sub_zero]
    rw [if_neg h,if_pos (lt_of_not_ge h),sub_self]
  rw [eq,Pi.sub_def,((column ν i j).tsum_sub early),Survivor.duration]
  rw [add_comm,sub_add_cancel]

theorem post_price (K : Record (allWords D A) W S row base rows) (i : ℕ)
    (hs : 0 < slope) (fit : radius i ≤ traceRadius) (f : ℕ → ℕ)
    (paid : Summable (fun j => tick (i+j) * ((f j - j : ℕ) : ℝ))) :
    BddAbove (Set.range (ATG.price K.law i)) ↔
      Summable (fun j => ∑' k, afterReturn K.law i f j k) := by
  rw [ATG.budget_iff_exits K hs fit,ATG.clears,← Survivor.full_loss K fit,Survivor.swap]
  have early := early_finite K.law i f paid
  constructor
  · intro h
    apply (h.sub early).congr
    intro j
    rw [duration_partition K.law i f j,add_sub_cancel_left]
  intro h
  exact (early.add h).congr fun j => (duration_partition K.law i f j).symm

theorem late_survival (K : Record (allWords D A) W S row base rows) (i : ℕ)
    (hs : 0 < slope) (fit : radius i ≤ traceRadius) (f : ℕ → ℕ)
    (paid : Summable (fun j => tick (i+j) * ((f j - j : ℕ) : ℝ)))
    (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∃ᶠ j in atTop, ¬ caught K.law i j (f j) := by
  by_contra h
  have later := not_frequently.mp h
  apply bad
  apply (post_price K i hs fit f paid).mpr
  apply (summable_zero : Summable (fun _ : ℕ => (0:ℝ))).congr_atTop
  filter_upwards [later] with j hj
  have zero : afterReturn K.law i f j = 0 := by
    funext k
    rw [afterReturn,Pi.zero_apply]
    split
    · next le =>
      rw [interval,if_neg]
      exact fun mem => (free_iff.mp mem).2 (ReCut.carry le (not_not.mp hj))
    rfl
  simp [zero]


variable {y : (canonicalCtx E).GroupSpace} {i : ℕ}
    (T : ReturnClock seq hd axis y i)

theorem through_return :
    Summable (fun j => tick (i+j) * ((T.visit j + 1 - j : ℕ) : ℝ)) := by
  apply (T.paid.add (ticks_sum i)).congr
  intro j
  rw [show T.visit j + 1 - j = T.visit j - j + 1 by have := T.later j; omega,
    Nat.cast_add,Nat.cast_one,mul_add,mul_one]

theorem return_crossing (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (a b : Γ) (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∃ᶠ j in atTop, ∀ h, j ≤ h → h ≤ T.visit j → ¬ crosses B a b i j h := by
  refine (late_survival K i hs fit _ (through_return seq hd axis T) bad).mono fun j no => ?_
  exact fun h jh ht yes => no ((observed_crossing B hs a b _ _ _).mpr
    ⟨h,Nat.lt_succ_of_le ht,jh,yes⟩)


theorem unpaid_loss (K : Record (allWords D A) W S row base rows)
    (hs : 0 < slope) (fit : radius i ≤ traceRadius) {j k : ℕ} (jk : j+1 ≤ k)
    (vis : radius k < size K.law (i+k)) (miss : ¬ caught K.law i j (k+1)) :
    tick (i+k) * (6 * ((k:ℝ) - (j+1:ℕ))) ≤
      Real.log (diagonal K.law (i+k)) - Real.log (diagonal K.law (i+k+1)) := by
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have lo : tick (i+k) * threshold (i+k) ≤ clockPrice (i+k) := by
    rw [tick_eq,threshold,mul_comm (radius _),mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',
      mul_comm]
    exact clock_lower sm
  have le : i+j+1 ≤ i+k := by rw [Nat.add_assoc]; exact Nat.add_le_add_left jk i
  have span := (threshold_span ((radius_anti
    ((Nat.le_add_right i j).trans (Nat.le_succ _))).trans fit) le).1
  rw [show ((i+k:ℕ):ℝ) - ((i+j+1:ℕ):ℝ) = (k:ℝ) - (j+1:ℕ) by
    rw [Nat.add_assoc i j 1,Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub]] at span
  have slope_le : observed K.law i k ≤ threshold (i+j+1) :=
    le_of_not_gt fun h => miss ((last_edge K hs fit).mpr ⟨Nat.le_of_succ_le jk,h⟩)
  rw [Waiting.observed,if_pos vis,secant] at slope_le
  have hp := tick_pos (i+k)
  have up := (div_le_iff₀ hp).mp slope_le
  rw [mul_comm] at up
  have lp := mul_le_mul_of_nonneg_left span hp.le
  rw [mul_add] at lp
  have x := (radius_positive k).trans vis
  rw [size_eq K] at x
  have z := x.trans_le (limit_order S.pair.axial hs (radius_positive _)
    (radius_anti (Nat.le_succ (i+k)))).2
  rw [size_eq K,size_eq K] at up
  rw [exact_diagonal K,exact_diagonal K,Real.log_mul
    (zoomWeight_pos (radius_positive _) (sm.trans_lt radius_lt)).ne' x.ne',
    Real.log_mul (zoomWeight_pos (radius_positive _)
      ((radius_anti (Nat.le_succ _)).trans_lt (sm.trans_lt radius_lt))).ne' z.ne']
  refine (le_sub_iff_add_le'.mpr (lp.trans lo)).trans ?_
  unfold clockPrice
  rw [show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)-(d-b) by intros; abel]
  exact sub_le_sub_left up _

theorem return_loss (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (nz : S.spectrum ≠ 0) (bad : ¬ BddAbove (Set.range (ATG.price K.law i))) :
    ∃ᶠ j in atTop, ∀ k, j+1 ≤ k → k ≤ T.visit j + resolution id (i+j) →
      tick (i+k) * (6 * ((k:ℝ) - (j+1:ℕ))) ≤
        Real.log (diagonal K.law (i+k)) - Real.log (diagonal K.law (i+k+1)) := by
  let f := fun j => T.visit j + resolution id (i+j) + 1
  have paid : Summable (fun j => tick (i+j) * ((f j - j : ℕ) : ℝ)) := by
    apply ((through_return seq hd axis T).add (resolution_sum id i)).congr
    intro j
    have := T.later j
    rw [show f j - j = (T.visit j + 1 - j) + resolution id (i+j) by unfold f; omega,
      Nat.cast_add,mul_add]
    rfl
  obtain ⟨cut,_,_,_,read,_⟩ := S.pair.spectral
  have pos : 0 < S.timeRead (radius i) := by
    rw [read _ (radius_positive _)]
    exact read_pos cut nz (radius_positive _)
  refine ((late_survival K i hs fit f paid bad).and_eventually
    (radius_small.eventually (gt_mem_nhds pos))).mono ?_
  rintro j ⟨miss,small⟩ k jk le
  refine unpaid_loss K hs fit jk ?_ (fun h => miss (ReCut.carry (Nat.succ_le_succ le) h))
  rw [size_eq K]
  exact (radius_anti (Nat.le_of_succ_le jk)).trans_lt (small.trans_le
    (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_add_right i k))).2)


/-- The first-return schedule depends only on the native phase. Failure
of positive unique calibration on a nonzero row forces strict decreases
through an unbounded number of ticks after the return. -/
theorem return_alternative (K : Record (allWords D A) W S row base rows)
    (hg : g.IsSimple) (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    (∃! b : ℝ, 0 < b ∧ Tendsto (diagonal K.law) atTop (𝓝 b) ∧
      ∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / b)) ∨
    (∀ k, diagonal K.law k = 0) ∨
    (∀ᵐ z ∂(C).haar, ∃ clock : ReturnClock seq hd axis z i,
      ∀ N : ℕ, ∃ᶠ j in atTop, ∀ k, j+2 ≤ k → k ≤ clock.visit j + N →
        diagonal K.law (i+k+1) < diagonal K.law (i+k)) := by
  by_cases paid : BddAbove (Set.range (ATG.price K.law i))
  · obtain ⟨_,fin⟩ := (ATG.grid_iff K hs fit).mp paid
    obtain ⟨b,h,lo,hi⟩ := Passage.positive hg hs S.pair.axial S.pair.spectral fit fin
    have diag := (diagonal_law K hg hs b).mpr h
    exact Or.inl ⟨b,⟨lo.trans_le hi,diag,record_calibration K hg hs (lo.trans_le hi) diag⟩,
      fun _ other => tendsto_nhds_unique other.2.1 diag⟩
  obtain ⟨cut,_,_,_,read,_⟩ := S.pair.spectral
  by_cases nz : S.spectrum = 0
  · right
    left
    intro k
    rw [exact_diagonal K,read _ (radius_positive _),nz,energyRead,integral_zero_measure,mul_zero]
  refine Or.inr (Or.inr ?_)
  filter_upwards [native_clock seq hd axis i] with z hz
  obtain ⟨clock⟩ := hz
  refine ⟨clock,fun N => ?_⟩
  have grows : Tendsto (fun j => resolution id (i+j)) atTop atTop :=
    (resolution_grows id).comp (tendsto_atTop_mono (fun j => Nat.le_add_left j i) tendsto_id)
  refine ((return_loss seq hd axis clock (K := K) hs fit nz paid).and_eventually
    (grows.eventually (eventually_ge_atTop N))).mono ?_
  rintro j ⟨loss,depth⟩ k small big
  have p (n : ℕ) (le : i ≤ n) : 0 < diagonal K.law n := by
    rw [exact_diagonal K,read _ (radius_positive _)]
    exact mul_pos (zoomWeight_pos (radius_positive _) ((radius_anti le).trans_lt
      (fit.trans_lt radius_lt))) (read_pos cut nz (radius_positive _))
  have diff : 0 < (k:ℝ) - (j+1:ℕ) := sub_pos.mpr (Nat.cast_lt.mpr small)
  have le := Nat.le_add_right i k
  apply (Real.log_lt_log_iff (p _ (le.trans (Nat.le_succ _))) (p _ le)).mp
  exact sub_pos.mp ((mul_pos (tick_pos _) (mul_pos (by norm_num : (0:ℝ) < 6) diff)).trans_le
    (loss k (Nat.le_of_succ_le small) (big.trans (Nat.add_le_add_left depth _))))

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.native_clock
#print axioms NativePisotInterface.Singular.Past.Wilson.early_finite
#print axioms NativePisotInterface.Singular.Past.Wilson.duration_partition
#print axioms NativePisotInterface.Singular.Past.Wilson.post_price
#print axioms NativePisotInterface.Singular.Past.Wilson.late_survival
#print axioms NativePisotInterface.Singular.Past.Wilson.through_return
#print axioms NativePisotInterface.Singular.Past.Wilson.return_crossing
#print axioms NativePisotInterface.Singular.Past.Wilson.unpaid_loss
#print axioms NativePisotInterface.Singular.Past.Wilson.return_loss
#print axioms NativePisotInterface.Singular.Past.Wilson.return_alternative
