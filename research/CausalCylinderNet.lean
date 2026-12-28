import research.CausalCylinderSlow
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

open PisotSpec.NoRealTrap
noncomputable section
variable {n : ℕ} {sigma : PisotSpec.Subst n} {beta : ℝ} {ell : Fin n → ℝ}

variable (len : sigma.LengthVec beta ell) (ex : 1 < beta) (x y : Fin n)
  (ν : History.Law) (i : ℕ)

open MeasureTheory Filter Topology _root_.YangMills
open scoped Classical
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record A W S row base rows)

theorem stop_exists (fit : radius i ≤ traceRadius) (k : ℕ) :
    ∃ j : ℕ, Waiting.observed ν i k ≤ threshold (i+j+1) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((Waiting.observed ν i k - threshold i) / 6)
  refine ⟨j,le_trans ?_ (threshold_span fit
    ((Nat.le_add_right i j).trans (Nat.le_succ _))).1⟩
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 6),mul_comm] at hj
  rw [Nat.succ_eq_add_one,Nat.add_assoc,Nat.cast_add,add_sub_cancel_left]
  exact sub_le_iff_le_add'.mp (hj.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ j)) (by norm_num)))

def frontier (fit : radius i ≤ traceRadius) (k : ℕ) :=
  Nat.find (stop_exists ν i fit k)

theorem front_iff (fit : radius i ≤ traceRadius) (k j : ℕ) :
    j < frontier ν i fit k ↔ threshold (i+j+1) < Waiting.observed ν i k := by
  constructor
  · exact fun lt => lt_of_not_ge (Nat.find_min (stop_exists ν i fit k) lt)
  intro above
  apply lt_of_not_ge
  intro le
  let a := frontier ν i fit k
  have ij : i+a+1 ≤ i+j+1 := Nat.succ_le_succ (Nat.add_le_add_left le i)
  have sm := (radius_anti ((Nat.le_add_right i a).trans (Nat.le_succ _))).trans fit
  have step := (threshold_span sm ij).1
  have pos : 0 ≤ 6 * (((i+j+1:ℕ):ℝ) - ((i+a+1:ℕ):ℝ)) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr ij))
  exact above.not_ge ((Nat.find_spec (stop_exists ν i fit k)).trans
    ((le_add_of_nonneg_right pos).trans step))

theorem frontier_matches (hs : 0 < slope) (fit : radius i ≤ traceRadius) (k j : ℕ) :
    caught C.law i j (k+1) ↔ j ≤ k ∧ j < frontier C.law i fit k := by
  rw [last_edge C hs fit,front_iff]

def widthAt (i j : ℕ) := threshold (i+j+1) - threshold (i+j)
def signedRow (x y : Fin n) (k p : ℕ) :=
  (∑ j ∈ Finset.range p, cell x y k j) - ∑ j ∈ Finset.range (k+1), cell x y k j
def netSheet (fit : radius i ≤ traceRadius) (H : ℕ) :=
  ∑ k ∈ Finset.range H, signedRow x y k (frontier ν i fit k)
def weightedPrice (x y : Fin n) (i : ℕ) (v : Fin n → ℤ) :=
  price x i v * widthAt i (v y).toNat

theorem weighted_cell (ne : x ≠ y) (k j : ℕ) :
    ev (weightedPrice x y i) (cell x y k j y) = tick (i+k) * widthAt i j := by
  rw [vertical x y ne,ev_sub,ev_mon,ev_mon,weightedPrice,weightedPrice]
  have coord (l : ℕ) : (site x y l j y).toNat = j := by simp [site,ne.symm]
  rw [coord,coord,← sub_mul]
  have h := cell_price ne i k j
  rw [vertical x y ne,ev_sub,ev_mon,ev_mon] at h
  rw [h]

theorem weighted_row (ne : x ≠ y) (k p : ℕ) :
    ev (weightedPrice x y i) (signedRow x y k p y) =
      tick (i+k) * (threshold (i+p) - threshold (i+k+1)) := by
  have partialSum (l : ℕ) : ∑ j ∈ Finset.range l, widthAt i j =
      threshold (i+l) - threshold i := by
    simpa only [widthAt,Nat.add_assoc,Nat.add_zero] using
      Finset.sum_range_sub (fun j => threshold (i+j)) l
  rw [signedRow,Pi.sub_apply,Finset.sum_apply,Finset.sum_apply,ev_sub,ev_sum,ev_sum]
  simp_rw [weighted_cell x y i ne]
  rw [← Finset.mul_sum,← Finset.mul_sum,partialSum,partialSum,
    ← mul_sub,sub_sub_sub_cancel_right,← Nat.add_assoc]


def measuredEdge (ν : History.Law) (i : ℕ) (fit : radius i ≤ traceRadius) (k : ℕ) :=
  tick (i+k) * (Waiting.observed ν i k - threshold (i+frontier ν i fit k))

def clockEdge (i k : ℕ) :=
  tick (i+k) * threshold (i+k+1) - clockPrice (i+k)

theorem measured_nonneg (hs : 0 < slope) (k : ℕ) :
    0 ≤ Waiting.observed C.law i k := by
  rw [Waiting.observed]
  split
  · next h =>
    have p := (radius_positive k).trans h
    have ord : size C.law (i+k) ≤ size C.law (i+k+1) := by
      rw [size_eq C,size_eq C]
      exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_succ _))).2
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log p ord)) (tick_pos _).le
  exact le_rfl

theorem measured_sum (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Summable (measuredEdge C.law i fit) := by
  apply Summable.of_norm_bounded ((ticks_sum i).mul_right (threshold i + 10))
  intro k
  rw [measuredEdge,Real.norm_eq_abs,abs_mul,abs_of_pos (tick_pos _)]
  apply mul_le_mul_of_nonneg_left _ (tick_pos _).le
  have tp := threshold_positive fit
  have up : Waiting.observed C.law i k ≤ threshold (i+frontier C.law i fit k) + 10 :=
    (Nat.find_spec (stop_exists C.law i fit k)).trans
      (entry_cost ((radius_anti (Nat.le_add_right i _)).trans fit))
  refine abs_sub_le_iff.mpr ⟨(sub_le_iff_le_add'.mpr up).trans
    (le_add_of_nonneg_left tp.le),?_⟩
  cases e : frontier C.law i fit k with
  | zero =>
    rw [Nat.add_zero]
    exact (sub_le_self _ (measured_nonneg i C hs k)).trans (le_add_of_nonneg_right (by norm_num))
  | succ j =>
    have lt := (front_iff C.law i fit k j).mp (by rw [e]; exact Nat.lt_succ_self j)
    rw [Nat.add_succ]
    exact (sub_nonpos.mpr lt.le).trans (add_nonneg tp.le (by norm_num))

theorem clock_sum (fit : radius i ≤ traceRadius) :
    Summable (clockEdge i) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) ((ticks_sum i).mul_right 10)
  · rw [clockEdge,sub_nonneg,tick_eq,threshold,mul_assoc,
      mul_div_cancel₀ _ (radius_positive _).ne',mul_comm (radius _)]
    exact clock_upper ((radius_anti (Nat.le_add_right i k)).trans fit)
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have lower : tick (i+k) * threshold (i+k) ≤ clockPrice (i+k) := by
    rw [tick_eq,threshold,mul_comm (radius _),mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',
      mul_comm]
    exact clock_lower sm
  have upper := mul_le_mul_of_nonneg_left (entry_cost sm) (tick_pos (i+k)).le
  rw [mul_add] at upper
  exact sub_le_iff_le_add'.mpr (upper.trans (add_le_add lower le_rfl))


def hiddenEdge (ν : History.Law) (i k : ℕ) :=
  tick (i+k) * (secant ν (i+k) - Waiting.observed ν i k)

theorem hidden_sum (hs : 0 < slope) : Summable (hiddenEdge C.law i) := by
  obtain ⟨cut,_,_,_,read,_⟩ := S.pair.spectral
  apply (summable_zero : Summable (fun _ : ℕ => (0:ℝ))).congr_atTop
  by_cases z : S.spectrum = 0
  · have nil (k : ℕ) : size C.law k = 0 := by
      rw [size_eq C,read _ (radius_positive k),z,energyRead,integral_zero_measure]
    filter_upwards with k
    simp [hiddenEdge,Waiting.observed,secant,nil]
  have pos := read_pos cut z (radius_positive i)
  rw [← read _ (radius_positive i)] at pos
  filter_upwards [radius_small.eventually (gt_mem_nhds pos)] with k small
  have vis : radius k < size C.law (i+k) := by
    rw [size_eq C]
    exact small.trans_le (limit_order S.pair.axial hs (radius_positive _)
      (radius_anti (Nat.le_add_right i k))).2
  rw [hiddenEdge,Waiting.observed,if_pos vis,sub_self,mul_zero]

def edges (ν : History.Law) (i : ℕ) (fit : radius i ≤ traceRadius) (k : ℕ) :=
  measuredEdge ν i fit k + clockEdge i k + hiddenEdge ν i k

theorem edges_sum (hs : 0 < slope) (fit : radius i ≤ traceRadius) :
    Summable (edges C.law i fit) :=
  ((measured_sum i C hs fit).add (clock_sum i fit)).add (hidden_sum i C hs)

def logReading (ν : History.Law) (k : ℕ) :=
  Real.log (zoomWeight (radius k)) + Real.log (size ν k)

def net (fit : radius i ≤ traceRadius) (H : ℕ) :=
  ev (weightedPrice x y i) (netSheet x y ν i fit H y)

theorem net_balance (ne : x ≠ y) (fit : radius i ≤ traceRadius) (H : ℕ) :
    net x y ν i fit H + (∑ k ∈ Finset.range H, edges ν i fit k) =
      logReading ν (i+H) - logReading ν i := by
  have tel := Finset.sum_range_sub (fun k => logReading ν (i+k)) H
  rw [Nat.add_zero] at tel
  rw [← tel,net,netSheet,Finset.sum_apply,ev_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weighted_row x y i ne,edges,measuredEdge,clockEdge,hiddenEdge,
    mul_sub _ (secant _ _) _,secant,mul_div_cancel₀ _ (tick_pos _).ne',
    clockPrice,logReading,logReading,← Nat.add_assoc]
  ring

theorem net_to_log (ne : x ≠ y) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {b : ℝ} (h : Tendsto (net x y C.law i fit) atTop (𝓝 b)) :
    Tendsto (fun H => logReading C.law (i+H)) atTop
      (𝓝 (b + (∑' k, edges C.law i fit k) + logReading C.law i)) := by
  apply ((h.add (edges_sum i C hs fit).hasSum.tendsto_sum_nat).add_const
    (logReading C.law i)).congr
  intro H
  rw [net_balance x y C.law i ne fit H,sub_add_cancel]


open _root_.NativePisotInterface.Singular.Past.Wilson

theorem trace_from_log (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    {a : ℝ} (h : Tendsto (fun H => logReading C.law (i+H)) atTop (𝓝 a)) :
    Tendsto (NativePisotInterface.Singular.Past.Wilson.diagonal C.law) atTop (𝓝 (Real.exp a)) := by
  have w : Tendsto (fun H => zoomWeight (radius (i+H))) atTop (𝓝 0) :=
    weight_zero.comp ((show Tendsto radius atTop (𝓝[>] (0:ℝ)) from
      tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩).comp
        (tendsto_atTop_mono (fun j => Nat.le_add_left j i) tendsto_id))
  have eq (H : ℕ) : Real.exp (logReading C.law (i+H)) =
      zoomWeight (radius (i+H)) * Real.exp (Real.log (S.timeRead (radius (i+H)))) := by
    rw [logReading,Real.exp_add,Real.exp_log (zoomWeight_pos (radius_positive _)
      ((radius_anti (Nat.le_add_right i H)).trans_lt (fit.trans_lt radius_lt))),size_eq C]
  rw [← tendsto_add_atTop_iff_nat i]
  have down := h.rexp.sub w
  rw [sub_zero] at down
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le down h.rexp (fun H => ?_) (fun H => ?_)
  all_goals
    rw [eq, Nat.add_comm H i,exact_diagonal C]
    rcases (limit_order S.pair.axial hs (radius_positive (i+H)) le_rfl).1.eq_or_lt with z|p
    · simp only [← z,Real.log_zero,Real.exp_zero,mul_one,mul_zero,sub_self]
      first | exact le_rfl | exact mul_nonneg (pow_nonneg (radius_positive _).le _) (sq_nonneg _)
    · rw [Real.exp_log p] <;> exact sub_le_self _ (mul_nonneg (pow_nonneg (radius_positive _).le _) (sq_nonneg _))

def signedCoefficient (ν : History.Law) (i : ℕ) (fit : radius i ≤ traceRadius) (b : ℝ) :=
  Real.exp (b + (∑' k, edges ν i fit k) + logReading ν i)

theorem signed_calibration (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {b : ℝ}
    (h : Tendsto (net x y C.law i fit) atTop (𝓝 b)) :
    let z := signedCoefficient C.law i fit b
    0 < z ∧ UVRead S.timeRead z ∧
      (∀ c, S.Calibrated c ↔ c = Real.sqrt (target g / z)) := by
  have d := trace_from_log i C hs fit (net_to_log x y i C ne hs fit h)
  exact ⟨Real.exp_pos _,(diagonal_law C hg hs _).mp d,record_calibration C hg hs (Real.exp_pos _) d⟩

theorem signed_closed (fit : radius i ≤ traceRadius) (H : ℕ) :
    bd (netSheet x y ν i fit H) = 0 := by
  rw [netSheet,bd_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have zero (p : ℕ) : bd (∑ j ∈ Finset.range p, cell x y k j) = 0 := by
    rw [bd_sum]
    exact Finset.sum_eq_zero fun j _ => pair_closed [y] [x] _
  rw [signedRow,bd_sub,zero,zero,sub_self]

include len ex in
theorem signed_slow (slow : TileChains.Slow sigma ell (cell x y 0 0))
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    TileChains.Slow sigma ell (netSheet x y ν i fit H) := by
  have hb := (zero_lt_one.trans ex).le
  refine TileChains.Slow.sum len hb _ _ fun k _ => ?_
  have each (p : ℕ) : TileChains.Slow sigma ell (∑ j ∈ Finset.range p, cell x y k j) :=
    TileChains.Slow.sum len hb _ _ fun j _ => (translated_cell x y k j).symm ▸ slow.mon_smul _
  exact (each _).sub len hb (each _)


theorem signed_iff (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    (∃ b, Tendsto (net x y C.law i fit) atTop (𝓝 b)) ↔
      ∃ z : ℝ, 0 < z ∧ UVRead S.timeRead z := by
  constructor
  · rintro ⟨b,h⟩
    have out := signed_calibration x y i C ne hg hs fit h
    exact ⟨_,out.1,out.2.1⟩
  rintro ⟨z,p,lim⟩
  have pos := (diagonal_law C hg hs z).mpr lim
  have shift : Tendsto (fun k => NativePisotInterface.Singular.Past.Wilson.diagonal
      C.law (i+k)) atTop (𝓝 z) :=
    pos.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k i) tendsto_id)
  have part := ((shift.log p.ne').sub_const (logReading C.law i)).sub
    (edges_sum i C hs fit).hasSum.tendsto_sum_nat
  refine ⟨_,part.congr' ?_⟩
  filter_upwards [shift.eventually (lt_mem_nhds p)] with H positive
  rw [exact_diagonal C] at positive
  have w := zoomWeight_pos (radius_positive (i+H))
    ((radius_anti (Nat.le_add_right i H)).trans_lt (fit.trans_lt radius_lt))
  have val := pos_of_mul_pos_right positive w.le
  apply sub_eq_iff_eq_add.mpr
  rw [net_balance x y C.law i ne fit H,exact_diagonal C,Real.log_mul w.ne' val.ne']
  simp only [logReading,size_eq C]

theorem net_upper (ne : x ≠ y) (hg : g.IsSimple) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (net x y C.law i fit)) := by
  have cap : ∀ᶠ H in atTop, logReading C.law (i+H) ≤ 0 := by
    have lim := weight_zero.comp ((show Tendsto radius atTop (𝓝[>] (0:ℝ)) from
      tendsto_nhdsWithin_iff.mpr ⟨radius_small,Eventually.of_forall radius_positive⟩).comp
        (show Tendsto (fun H => i+H) atTop atTop from
          tendsto_atTop_mono (fun j => Nat.le_add_left j i) tendsto_id))
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with H tiny
    have fit' := (radius_anti (Nat.le_add_right i H)).trans fit
    have p := radius_positive (i+H)
    have w := zoomWeight_pos p (fit'.trans_lt radius_lt)
    rw [logReading,size_eq C]
    rcases (limit_order S.pair.axial hs p le_rfl).1.eq_or_lt with z|v
    · rw [← z,Real.log_zero,add_zero]
      exact Real.log_nonpos w.le tiny.le
    rw [← Real.log_mul w.ne' v.ne']
    exact Real.log_nonpos (mul_pos w v).le (limit_cap S.pair.axial p fit' hg hs)
  have edge := (edges_sum i C hs fit).hasSum.tendsto_sum_nat
  let L := ∑' k, edges C.law i fit k
  have low := edge.eventually (lt_mem_nhds (sub_lt_self L zero_lt_one))
  obtain ⟨N,after⟩ := eventually_atTop.1 (cap.and low)
  let f := net x y C.law i fit
  obtain ⟨M,early⟩ := ((Finset.range N).finite_toSet.image f).bddAbove
  refine ⟨max M (0 - logReading C.law i - (L-1)),?_⟩
  rintro _ ⟨H,rfl⟩
  rcases lt_or_ge H N with a|b
  · exact (early ⟨H,Finset.mem_range.mpr a,rfl⟩).trans (le_max_left _ _)
  have bounds := after H b
  apply le_max_of_le_right
  apply le_sub_iff_add_le.mpr
  exact (add_le_add le_rfl bounds.2.le).trans
    ((net_balance x y C.law i ne fit H).le.trans (sub_le_sub bounds.1 le_rfl))


end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.frontier_matches
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.weighted_row
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.edges_sum
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.net_balance
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.trace_from_log
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_calibration
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_closed
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_slow
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.signed_iff
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.net_upper
