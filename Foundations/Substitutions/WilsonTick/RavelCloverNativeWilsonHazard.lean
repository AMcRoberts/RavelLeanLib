import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonMidpoint
/-! # First-exit conditioning between consecutive odd Wilson addresses -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace GridProduct
variable {ρ : Measure ℝ} {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i j n : ℕ}

variable {N p : ℕ}

def remain (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :=
  1 + read g slope N p (2*q+1)

def hazard (g : GaugeGroup) (slope : ℝ) (N p q : ℕ) :=
  (remain g slope N p q - remain g slope N p (q+1)) / remain g slope N p q

def middle (j n : ℕ) := radius j/2 + radius n/2

def cells (N i : ℕ) (w : ℕ × ℕ) :=
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  Finset.Ico (oddScale (radius n) N) (oddScale (middle j n) N)

theorem odd_mono {s t : ℝ} (le : s ≤ t) : oddScale s N ≤ oddScale t N :=
  Nat.floor_le_floor (by gcongr)

/-- The half strips are disjoint as actual integer indices, including
when the odd-address map collapses a whole strip to the empty set. -/
theorem no_double_charge (L : List (ℕ × ℕ)) (ord : Ordered L)
    (long : ∀ w ∈ L, 8 ≤ w.2) :
    L.Pairwise (fun w z => Disjoint (cells N i w) (cells N i z)) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons w L ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
    refine List.pairwise_cons.mpr ⟨?_,ih rest (fun z h => long z (List.mem_cons_of_mem _ h))⟩
    intro z hz
    have le := before z hz
    have len := long z (List.mem_cons_of_mem _ hz)
    have a := radius_anti (show i+(w.1+w.2-2) ≤ i+z.1+1 by omega)
    have b := radius_anti (show i+(w.1+w.2-2) ≤ i+(z.1+z.2-2) by omega)
    have sub := odd_mono (N := N) (show middle (i+z.1+1) (i+(z.1+z.2-2)) ≤
      radius (i+(w.1+w.2-2)) by unfold middle; linarith)
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact (Finset.mem_Ico.mp hq').2.not_ge (sub.trans (Finset.mem_Ico.mp hq).1)

theorem remain_pos (hs : 0 < slope) {q : ℕ} (lo : 1 ≤ q) (hi : 2*q+1 ≤ (p+1)*(N+2)) :
    0 < remain g slope N p q :=
  add_pos_of_pos_of_nonneg one_pos (read_order hs.le N p lo le_rfl hi).1

theorem hazard_range (hs : 0 < slope) {q : ℕ} (lo : 1 ≤ q)
    (hi : 2*(q+1)+1 ≤ (p+1)*(N+2)) :
    hazard g slope N p q ∈ Ico (0:ℝ) 1 := by
  have u := remain_pos (g := g) hs (N := N) (p := p) lo (by omega)
  have v := remain_pos (g := g) hs (N := N) (p := p) (by omega : 1 ≤ q+1) hi
  have le : remain g slope N p (q+1) ≤ remain g slope N p q :=
    add_le_add le_rfl (read_order hs.le N p lo (Nat.le_succ _) hi).2
  exact ⟨div_nonneg (sub_nonneg.mpr le) u.le,(div_lt_one u).mpr (sub_lt_self _ v)⟩

/-- Reflection positivity orders the conditional first-exit probabilities. -/
theorem hazard_step (hs : 0 < slope) {q : ℕ} (lo : 1 ≤ q)
    (hi : 2*(q+2)+1 ≤ (p+1)*(N+2)) :
    hazard g slope N p (q+1) ≤ hazard g slope N p q := by
  have u := remain_pos (g := g) hs (N := N) (p := p) lo (by omega)
  have v := remain_pos (g := g) hs (N := N) (p := p) (by omega : 1 ≤ q+1) (by omega)
  have sq := UV.reflect_three (g := g) hs lo (Nat.le_succ q) (Nat.le_succ (q+1)) hi (by omega)
  have dr := UV.drop_order (g := g) hs lo (Nat.le_succ q) hi
  rw [hazard,hazard,div_le_div_iff₀ v u]
  unfold remain
  unfold UV.oddRead at dr
  linarith only [sq,dr]

theorem interval_charge (hs : 0 < slope) {l r : ℕ}
    (low : 1 ≤ l) (le : l ≤ r) (hi : 2*r+1 ≤ (p+1)*(N+2)) :
    (∑ q ∈ Finset.Ico l r, hazard g slope N p q) ≤
      Real.log (remain g slope N p l) - Real.log (remain g slope N p r) := by
  induction r,le using Nat.le_induction with
  | base => simp
  | succ r le ih =>
    have u := remain_pos (g := g) hs (N := N) (p := p) (low.trans le) (by omega)
    have v := remain_pos (g := g) hs (N := N) (p := p) (by omega : 1 ≤ r+1) hi
    have h := Real.log_le_sub_one_of_pos (div_pos v u)
    rw [Real.log_div v.ne' u.ne'] at h
    rw [Finset.sum_Ico_succ_top le,hazard,sub_div,div_self u.ne']
    linarith only [h,ih (by omega)]

def debitAt (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) :=
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  Real.log (zoomWeight (middle j n)) - Real.log (zoomWeight (radius n)) -
    ∑ q ∈ cells N i w, hazard g slope N p q

theorem pay_one (hs : 0 < slope) (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested, |halfRatio (plusOne (UV.sample g slope m o a))
      (i+w.1+1) (i+(w.1+w.2-2))| ≤ Real.exp (debitAt g slope (m a.2) (o a.1) i w) := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : j ≤ n := by unfold j n; omega
  have sm : middle j n ≤ traceRadius := by
    unfold middle
    linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
  have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have np := radius_positive n
  have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  filter_upwards [pair_eventually S.pair.axial small 1] with a ord
  let l := oddScale (radius n) (m a.2)
  let r := oddScale (middle j n) (m a.2)
  have low : 1 ≤ l := ord.1.trans (odd_mono (radius_anti (Nat.le_succ n)))
  have lr : l ≤ r := odd_mono (by unfold middle; linarith only [radius_anti le])
  have hi : 2*r+1 ≤ (o a.1+1)*(m a.2+2) :=
    (address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let Y := remain g slope (m a.2) (o a.1)
  have lp : 0 < Y l := remain_pos hs low (by omega)
  have rp : 0 < Y r := remain_pos hs (low.trans lr) hi
  have wp := zoomWeight_pos mp (sm.trans_lt radius_lt)
  have wq := zoomWeight_pos np (small.trans_lt radius_lt)
  change |zoomWeight (middle j n) * Y r / (zoomWeight (radius n) * Y l)| ≤ _
  rw [abs_of_pos (div_pos (mul_pos wp rp) (mul_pos wq lp))]
  apply (Real.log_le_log_iff (div_pos (mul_pos wp rp) (mul_pos wq lp)) (Real.exp_pos _)).mp
  rw [Real.log_div (mul_pos wp rp).ne' (mul_pos wq lp).ne',Real.log_mul wp.ne' rp.ne',
    Real.log_mul wq.ne' lp.ne',Real.log_exp]
  change _ ≤ Real.log (zoomWeight (middle j n)) - Real.log (zoomWeight (radius n)) -
    ∑ q ∈ Finset.Ico l r, hazard g slope (m a.2) (o a.1) q
  have e := interval_charge (g := g) hs low lr hi
  unfold Y
  linarith only [e]

def net (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map (debitAt g slope N p i)).sum

theorem pay_all (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (L : List (ℕ × ℕ)) (long : ∀ w ∈ L, 8 ≤ w.2) :
    ∀ᶠ a in nested, |halfProduct (augmented g slope (m a.2) (o a.1)) i L| ≤
      Real.exp (net g slope (m a.2) (o a.1) i L) := by
  have lim : ∀ᶠ a in nested, |halfProduct (plusOne (UV.sample g slope m o a)) i L| ≤
      Real.exp (net g slope (m a.2) (o a.1) i L) := by
    induction L with
    | nil => simp [halfProduct,net]
    | cons w L ih =>
      filter_upwards [pay_one hs C fit w (long w List.mem_cons_self),
        ih (fun z hz => long z (List.mem_cons_of_mem _ hz))] with a h k
      simp only [net,halfProduct,List.map_cons,List.sum_cons,List.prod_cons,abs_mul,Real.exp_add]
      exact mul_le_mul h k (abs_nonneg _) (Real.exp_pos _).le
  obtain ⟨_,_,env⟩ := scale_bounds hg hs
  filter_upwards [lim,(hm.tendsto_atTop.comp nested_mesh).eventually env] with a h e
  have pos : 0 < envelope g slope (m a.2) (o a.1) := (e (o a.1)).2.1
  let c := scale g slope (m a.2) (o a.1) ^ 2
  have cp : 0 < c := by unfold c scale; positivity
  have eq (x y : ℕ) : halfRatio (plusOne (UV.sample g slope m o a)) x y =
      halfRatio (augmented g slope (m a.2) (o a.1)) x y := by
    have same (t : ℝ) : plusOne (UV.sample g slope m o a) t =
        c * augmented g slope (m a.2) (o a.1) t := by
      have one : c * envelope g slope (m a.2) (o a.1) = 1 := by
        rw [show c = scale g slope (m a.2) (o a.1)^2 from rfl,
          scale,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
      rw [augmented,mul_add,one]
      rfl
    unfold halfRatio
    simp only [same,mul_left_comm (zoomWeight _) c,mul_div_mul_left _ _ cp.ne']
  simp only [halfProduct,eq] at h
  exact h

theorem conditioned_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B c : ℝ} (rate : c < 43/192)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, net g slope (m a.2) (o a.1) i L ≤ B + c * bill i L) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  apply half_transfer hg hs C fit rate (B := B)
  intro L ord ok
  exact ((bound L ord ok).and_eventually (pay_all hg hs C fit L
    (fun w h => (ok w h).2))).mono fun _ h => h.2.trans (Real.exp_le_exp.mpr h.1)

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
