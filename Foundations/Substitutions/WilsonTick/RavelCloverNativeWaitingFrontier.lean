import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaiting

/-! # The last interval determines the entire waiting population

Two tangent inequalities at the common radius order adjacent logarithmic
secants. This lets us count the surviving suffix on the original law,
including levels at which the visibility test fails.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting
open MeasureTheory Filter Topology YangMills Set
open Bands.Wordwise
noncomputable section
open UV.Recut UV.Recut.SpectralBalance

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i j k : ℕ}

def secant (ν : History.Law) (n : ℕ) :=
  (Real.log (size ν (n+1)) - Real.log (size ν n)) / tick n

def observed (ν : History.Law) (i k : ℕ) :=
  if radius k < size ν (i+k) then secant ν (i+k) else 0

theorem secant_order (C : Record A W S row base rows) :
    Monotone (secant C.law) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  apply monotone_nat_of_le_succ
  intro n
  unfold secant
  simp only [size_eq C,read _ (radius_positive _)]
  by_cases nz : S.spectrum = 0
  · simp [nz,energyRead]
  have a := tangent cut hn nz (radius_positive (n+1)) (radius_positive n)
  have b := tangent cut hn nz (radius_positive (n+1)) (radius_positive (n+1+1))
  apply le_trans (b := mean S.spectrum (radius (n+1)))
  · rw [div_le_iff₀ (tick_pos _),tick]
    linarith only [a]
  · rw [le_div_iff₀ (tick_pos _),tick,mul_comm]
    exact b

theorem threshold_span (fit : radius i ≤ traceRadius) (le : i ≤ j) :
    threshold i + 6*((j:ℝ)-i) ≤ threshold j ∧
    threshold j ≤ threshold i + 10*((j:ℝ)-i) := by
  constructor
  · have a := depth_one fit
    have b := inv_anti₀ (zero_lt_one.trans_le a) (depth_mono le)
    have p : 6 ≤ targetMean i := by
      unfold targetMean
      linarith only [inv_le_one_of_one_le₀ a]
    have q : targetMean i ≤ targetMean j := by
      unfold targetMean
      linarith only [b]
    have u := mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ j+1)
    have v := mul_le_mul_of_nonneg_right p
      (sub_nonneg.mpr (show (i:ℝ) ≤ j by exact_mod_cast le))
    simp only [threshold,radius,div_inv_eq_mul]
    linarith only [u,v]
  · induction j, le using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have e := entry_cost ((radius_anti hj).trans fit)
      push_cast
      linarith only [ih,e]

theorem threshold_positive (fit : radius i ≤ traceRadius) : 0 < threshold i := by
  apply div_pos _ (radius_positive _)
  unfold targetMean
  linarith only [inv_le_one_of_one_le₀ (depth_one fit)]

theorem edge_iff (ν : History.Law) {n : ℕ} (p : 0 < size ν n)
    (q : 0 < size ν (n+1)) (a : ℝ) :
    Real.exp (a*tick n)*size ν n < size ν (n+1) ↔ a < secant ν n := by
  rw [← Real.log_lt_log_iff (mul_pos (Real.exp_pos _) p) q,
    Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp,secant,
    lt_div_iff₀ (tick_pos _),lt_sub_iff_add_lt]

theorem last_edge (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    caught C.law i j (k+1) ↔ j ≤ k ∧ threshold (i+j+1) < observed C.law i k := by
  have ord {a b : ℕ} (le : a ≤ b) : size C.law a ≤ size C.law b := by
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive b) (radius_anti le)).2
  have pos := threshold_positive ((radius_anti (show i ≤ i+j+1 by omega)).trans fit)
  constructor
  · rintro ⟨h,hk,jh,lo,paid⟩
    have le : h ≤ k := Nat.le_of_lt_succ hk
    have vis := (radius_anti le).trans_lt (lo.trans_le (ord (Nat.add_le_add_left le i)))
    have p := (radius_positive h).trans lo
    rw [observed,if_pos vis]
    exact ⟨jh.trans le,((edge_iff _ p (p.trans_le (ord (Nat.le_succ _))) _).mp paid).trans_le
      (secant_order C (Nat.add_le_add_left le i))⟩
  · rintro ⟨jk,h⟩
    unfold observed at h
    split at h
    · rename_i vis
      have p := (radius_positive k).trans vis
      exact ⟨k,Nat.lt_succ_self _,jk,vis,
        (edge_iff _ p (p.trans_le (ord (Nat.le_succ _))) _).mpr h⟩
    · exact False.elim ((not_lt_of_ge pos.le) h)

/-- The same cut counts both the old entries and the complete population.
Index k+1 is fresh and is included even if every payment succeeded. -/
theorem suffix (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    ∃ a ≤ k+1,
      (∀ j ≤ k+1, (j < a ↔ j ≤ k ∧ threshold (i+j+1) < observed C.law i k)) ∧
      ∀ n ≤ k+2, ∑ j ∈ Finset.range n, live C.law i j (k+1) = ((n-a : ℕ) : ℝ) := by
  classical
  have ex : ∃ j, ¬ caught C.law i j (k+1) := by
    refine ⟨k+1,?_⟩
    rw [last_edge C hs fit]
    simp
  let a := Nat.find ex
  have ha : ¬ caught C.law i a (k+1) := Nat.find_spec ex
  have small : a ≤ k+1 := by
    apply Nat.find_min' ex
    rw [last_edge C hs fit]
    simp
  have initial (j : ℕ) : j < a ↔ caught C.law i j (k+1) := by
    constructor
    · intro h
      exact not_not.mp (Nat.find_min ex h)
    · intro h
      by_contra! aj
      obtain ⟨jk,t⟩ := (last_edge C hs fit).mp h
      have le : i+a+1 ≤ i+j+1 := by omega
      have b := (threshold_span ((radius_anti (show i ≤ i+a+1 by omega)).trans fit) le).1
      have nn : (↑(i+a+1 : ℕ) : ℝ) ≤ ↑(i+j+1 : ℕ) := by exact_mod_cast le
      exact ha ((last_edge C hs fit).mpr ⟨aj.trans jk,by linarith only [b,t,nn]⟩)
  refine ⟨a,small,fun j _ => (initial j).trans (last_edge C hs fit),?_⟩
  intro n bound
  clear bound
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,live,← initial n]
    by_cases h : n < a
    · rw [if_pos h,Nat.sub_eq_zero_of_le h.le,Nat.sub_eq_zero_of_le h]
      simp
    · rw [if_neg h,show n+1-a=n-a+1 by omega]
      simp

/-- Old survivors have priority in the initial segment of payments.
An interval containing r births therefore determines its own inheritance. -/
theorem inherited_exact (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k r : ℕ) :
    inherited C.law i k r = max 0 (count C.law i (k+r) - r) := by
  cases r with
  | zero =>
    simp only [inherited,count,Nat.add_zero,Nat.cast_zero,sub_zero]
    exact (max_eq_right (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1)).symm
  | succ r =>
    obtain ⟨a,le,_,sum⟩ := suffix C hs fit (k+r)
    unfold inherited count
    rw [← Nat.add_assoc,sum (k+1) (by omega),sum (k+r+1+1) (by omega),
      Nat.cast_sub (by omega : a ≤ k+r+1+1)]
    by_cases ak : a ≤ k+1
    · rw [Nat.cast_sub ak]
      have e : (a:ℝ) ≤ ↑(k+1 : ℕ) := by exact_mod_cast ak
      push_cast at e ⊢
      rw [max_eq_right (by linarith)]
      ring
    · rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ a),Nat.cast_zero]
      have e : (↑(k+1 : ℕ) : ℝ) ≤ a := by exact_mod_cast (show k+1 ≤ a by omega)
      push_cast at e ⊢
      rw [max_eq_left (by linarith)]

/-- The discrepancy is in energy units. There is no visibility or
nonzero-spectrum premise. The initial cutoff costs a fixed intercept. -/
theorem population_price (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    let d := max 0 (threshold (i+k+1) - observed C.law i k)
    6 * (count C.law i (k+1) - 2) ≤ d ∧
      d ≤ threshold i + 10 * (count C.law i (k+1) - 1) := by
  dsimp only
  obtain ⟨a,le,front,sum⟩ := suffix C hs fit k
  unfold count
  rw [sum (k+1+1) (by omega),Nat.cast_sub (by omega : a ≤ k+1+1)]
  have ak : (a:ℝ) ≤ ↑(k+1 : ℕ) := by exact_mod_cast le
  have tp := threshold_positive fit
  push_cast at ak ⊢
  constructor
  · by_cases h : a ≤ k
    · have no : observed C.law i k ≤ threshold (i+a+1) := by
        apply le_of_not_gt
        intro t
        exact (lt_irrefl a) ((front a le).mpr ⟨h,t⟩)
      have b := (threshold_span ((radius_anti (show i ≤ i+a+1 by omega)).trans fit)
        (show i+a+1 ≤ i+k+1 by omega)).1
      push_cast at b
      exact le_max_of_le_right (by linarith only [b,no])
    · have eq : a = k+1 := by omega
      subst a
      push_cast
      exact le_max_of_le_left (by linarith)
  · apply max_le (by linarith only [tp,ak])
    cases a with
    | zero =>
      have nn : 0 ≤ observed C.law i k := by
        unfold observed
        split
        · rename_i vis
          have p := (radius_positive k).trans vis
          have ord : size C.law (i+k) ≤ size C.law (i+k+1) := by
            rw [size_eq C,size_eq C]
            exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_succ _))).2
          exact div_nonneg (sub_nonneg.mpr (Real.log_le_log p ord)) (tick_pos _).le
        · exact le_rfl
      have b := (threshold_span fit (show i ≤ i+k+1 by omega)).2
      push_cast at b ⊢
      linarith only [b,nn]
    | succ a =>
      have hit := ((front a (by omega)).mp (Nat.lt_succ_self a)).2
      have b := (threshold_span ((radius_anti (show i ≤ i+a+1 by omega)).trans fit)
        (show i+a+1 ≤ i+k+1 by omega)).2
      push_cast at b ⊢
      linarith only [b,hit,tp]

/-- The exact charge on a single physical interval. A failed visibility
test earns no gain, even when the formal logarithm is defined at zero. -/
def debit (ν : History.Law) (i k : ℕ) :=
  max 0 (clockPrice (i+k) - tick (i+k) * observed ν i k)

theorem interval_cost (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (k : ℕ) :
    6 * tick (i+k) * count C.law i (k+1) ≤ debit C.law i k + 22 * tick (i+k) ∧
    debit C.law i k ≤ tick (i+k) * (threshold i + 10 * count C.law i (k+1)) := by
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have p := tick_pos (i+k)
  have lo : tick (i+k) * threshold (i+k) ≤ clockPrice (i+k) := by
    rw [tick_eq,threshold,mul_comm (radius _),mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',
      mul_comm]
    exact clock_lower sm
  have hi : clockPrice (i+k) ≤ tick (i+k) * threshold (i+k+1) := by
    rw [tick_eq,threshold,mul_assoc,mul_div_cancel₀ _ (radius_positive _).ne',mul_comm]
    exact clock_upper sm
  have step := mul_le_mul_of_nonneg_left (entry_cost sm) p.le
  obtain ⟨u,v⟩ := population_price C hs fit k
  have a := mul_le_mul_of_nonneg_left u p.le
  have b := mul_le_mul_of_nonneg_left v p.le
  rw [mul_max_of_nonneg _ _ p.le,mul_zero] at a b
  unfold debit
  constructor
  · have x : 0 ≤ max 0 (clockPrice (i+k)-tick (i+k)*observed C.law i k) := le_max_left _ _
    have y : clockPrice (i+k)-tick (i+k)*observed C.law i k ≤
        max 0 (clockPrice (i+k)-tick (i+k)*observed C.law i k) := le_max_right _ _
    rcases le_max_iff.mp a with h|h
    · linarith only [h,x,p]
    · linarith only [h,y,step,lo]
  · obtain ⟨x,y⟩ := max_le_iff.mp b
    apply max_le <;> linarith only [x,y,p,hi]

theorem ticks_sum (i : ℕ) : Summable (fun k => tick (i+k)) := by
  refine summable_of_sum_range_le (fun k => (tick_pos (i+k)).le)
    (show ∀ K, ∑ k ∈ Finset.range K, tick (i+k) ≤ radius i from ?_)
  intro K
  have e : ∑ k ∈ Finset.range K, tick (i+k) = radius i-radius (i+K) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
  rw [e]
  exact sub_le_self _ (radius_positive _).le

theorem adjacent_ticks (n : ℕ) :
    tick (n+1) ≤ tick n ∧ tick n ≤ 3 * tick (n+1) := by
  rw [tick_eq,tick_eq,mul_comm (radius n),mul_left_comm (3:ℝ) (radius (n+1))]
  constructor
  · exact mul_le_mul_of_nonneg_left (radius_anti (by omega)) (radius_positive _).le
  · apply mul_le_mul_of_nonneg_left _ (radius_positive _).le
    unfold radius
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem waiting_cost_iff (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (range (costAt C.law i)) ↔ Summable (debit C.law i) := by
  let f : ℕ → ℝ := fun k => tick (i+k) * count C.law i k
  have nn (k : ℕ) : 0 ≤ count C.law i k :=
    Finset.sum_nonneg fun j _ => (bounds C.law i j k).1
  have fp (k : ℕ) : 0 ≤ f k := mul_nonneg (tick_pos _).le (nn k)
  have eq (K : ℕ) : costAt C.law i K = ∑ k ∈ Finset.range K, f k := rfl
  constructor
  · rintro ⟨B,h⟩
    have sf : Summable f := summable_of_sum_range_le fp
      (show ∀ K, ∑ k ∈ Finset.range K, f k ≤ B from fun K => by
        rw [← eq]; exact h ⟨K,rfl⟩)
    have tail : Summable (fun k => f (k+1)) := (summable_nat_add_iff 1).mpr sf
    refine Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (fun k => ?_)
      (((ticks_sum i).mul_left (threshold i)).add (tail.mul_left 30))
    have a := (interval_cost C hs fit k).2
    have b := mul_le_mul_of_nonneg_right (adjacent_ticks (i+k)).2 (nn (k+1))
    change debit C.law i k ≤ threshold i * tick (i+k) + 30 * f (k+1)
    unfold f
    rw [← Nat.add_assoc]
    linarith only [a,b]
  · intro pay
    have sf : Summable f := by
      apply (summable_nat_add_iff 1).mp
      refine Summable.of_nonneg_of_le (fun k => fp (k+1)) (fun k => ?_)
        (pay.add ((ticks_sum i).mul_left 22))
      have a := (interval_cost C hs fit k).1
      have b := mul_le_mul_of_nonneg_right (adjacent_ticks (i+k)).1 (nn (k+1))
      have c := mul_nonneg (tick_pos (i+k)).le (nn (k+1))
      change f (k+1) ≤ debit C.law i k + 22 * tick (i+k)
      unfold f
      rw [← Nat.add_assoc]
      linarith only [a,b,c]
    refine ⟨∑' k, f k,?_⟩
    rintro _ ⟨K,rfl⟩
    rw [eq]
    exact sf.sum_le_tsum _ (fun k _ => fp k)

theorem debit_visible (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0)
    (vis : radius k < size C.law (i+k)) :
    debit C.law i k = excess S.spectrum (i+k) := by
  obtain ⟨cut,hn,_,_,read,_⟩ := S.pair.spectral
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have ip := (zoomWeight_pos (radius_positive _) (sm.trans_lt radius_lt)).ne'
  have jp := (zoomWeight_pos (radius_positive (i+k+1))
    ((radius_anti (Nat.le_succ _)).trans_lt (sm.trans_lt radius_lt))).ne'
  have p := (read_pos cut nz (radius_positive (i+k))).ne'
  have q := (read_pos cut nz (radius_positive (i+k+1))).ne'
  rw [debit,observed,if_pos vis,secant,mul_div_cancel₀ _ (tick_pos _).ne',
    size_eq C,size_eq C,read _ (radius_positive _),read _ (radius_positive _),
    excess,retained_exact cut hn nz,clockMass,Real.log_div p q,Real.log_div jp ip,clockPrice]
  congr 1
  ring

/-- A zero law fails the budget without any prior visibility assumption.
For a nonzero law, only a finite initial segment can fail visibility. -/
theorem exact_cost (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) :
    BddAbove (range (costAt C.law i)) ↔
      S.spectrum ≠ 0 ∧ Summable (fun k => excess S.spectrum (i+k)) := by
  rw [waiting_cost_iff C hs fit]
  obtain ⟨cut,_,_,_,read,_⟩ := S.pair.spectral
  by_cases nz : S.spectrum = 0
  · refine iff_of_false ?_ (fun h => h.1 nz)
    intro pay
    have lo (k : ℕ) : -debit C.law i k ≤ signed 0 (i+k) := by
      have z : size C.law (i+k) = 0 := by
        rw [size_eq C,read _ (radius_positive _),nz]
        simp [energyRead]
      rw [debit,observed,if_neg (not_lt.mpr (z.le.trans (radius_positive k).le)),
        mul_zero,sub_zero,signed]
      simp only [mean,energyRead,integral_zero_measure,div_zero,mul_zero,zero_sub]
      exact neg_le_neg (le_max_right _ _)
    obtain ⟨K,hK⟩ := ((zero_cannot_balance i).eventually_lt_atBot
      (-(∑' k, debit C.law i k))).exists
    have up := pay.sum_le_tsum (Finset.range K) (fun k _ => show 0 ≤ debit C.law i k from
      le_max_left _ _)
    have low := Finset.sum_le_sum (s := Finset.range K) (fun k _ => lo k)
    rw [Finset.sum_neg_distrib] at low
    exact (not_lt_of_ge ((neg_le_neg up).trans low)) hK
  have p : 0 < size C.law i := by
    rw [size_eq C,read _ (radius_positive _)]
    exact read_pos cut nz (radius_positive _)
  have tail : ∀ᶠ k in atTop, debit C.law i k = excess S.spectrum (i+k) := by
    filter_upwards [radius_small.eventually (gt_mem_nhds p)] with k hk
    apply debit_visible C fit nz
    apply lt_of_lt_of_le hk
    rw [size_eq C,size_eq C]
    exact (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_add_right i k))).2
  obtain ⟨N,hN⟩ := eventually_atTop.1 tail
  have eq : (fun k => debit C.law i (k+N)) = (fun k => excess S.spectrum (i+(k+N))) :=
    funext fun k => hN _ (Nat.le_add_left N k)
  rw [and_iff_right nz,← summable_nat_add_iff N,eq]
  exact summable_nat_add_iff (f := fun k => excess S.spectrum (i+k)) N

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting

