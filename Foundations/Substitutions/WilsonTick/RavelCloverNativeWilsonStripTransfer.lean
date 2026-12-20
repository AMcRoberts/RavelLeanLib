import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonCurvature

/-! # From a single conditioned strip to the whole Pisot rank budget

Each strip can be observed along its own frequent set of grids.
Pass to its unique product limit before combining the strips.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

def strip (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) :=
  let l := oddScale (radius (i+(w.1+w.2-2))) N
  let r := oddScale (middle (i+w.1+1) (i+(w.1+w.2-2))) N
  endPart g slope N p l r + weightedBend g slope N p l r

theorem strip_value (hs : 0 < slope) (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested, strip g slope (m a.2) (o a.1) i w =
      ∑ q ∈ cells (m a.2) i w, hazard g slope (m a.2) (o a.1) q := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : j ≤ n := by unfold j n; omega
  have sm : middle j n ≤ traceRadius := by
    unfold middle
    linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
  have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  filter_upwards [pair_eventually S.pair.axial small 2] with a ord
  let l := oddScale (radius n) (m a.2)
  let r := oddScale (middle j n) (m a.2)
  have low : 2 ≤ l := ord.1.trans (odd_mono (radius_anti (Nat.le_succ n)))
  have lr : l ≤ r := odd_mono (by unfold middle; linarith only [radius_anti le])
  have hi : 2*r+1 ≤ (o a.1+1)*(m a.2+2) :=
    (address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rcases lr.eq_or_lt with e|lt
  · change endPart _ _ _ _ l r + weightedBend _ _ _ _ l r =
      ∑ q ∈ Finset.Ico l r, hazard _ _ _ _ q
    rw [e]
    simp [endPart,weightedBend]
  exact (strip_exact hs (by omega : 1 ≤ l) lt hi).symm

theorem strip_on_planes (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested, strip g slope (m a.2) (o a.1) i w =
      ∫ U, packet g slope (m a.2) (o a.1) i [w] U ∂law g slope (m a.2) (o a.1) := by
  filter_upwards [strip_value hs C fit w long,
    packet_identity C fit [w] (by simpa)] with a h pair
  have eq := pair.2
  simp only [net,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at eq
  rw [h]
  simp only [debitAt,geometric] at eq
  linarith only [eq]

theorem limit_strip (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (w : ℕ × ℕ) (ok : window C.law i w.1 w.2 ∧ 8 ≤ w.2)
    {b c : ℝ} (pay : ∃ᶠ a in nested, geometric i w - (b+c*width i w.1 w.2 ^ 2) ≤
      strip g slope (m a.2) (o a.1) i w) :
    product (plusOne S.timeRead) i [w] ≤
      Real.exp (2*b+(2*c-25/96)*width i w.1 w.2 ^ 2) := by
  by_contra! high
  obtain ⟨a,earned,st,half,large⟩ := (pay.and_eventually
    ((strip_value hs C fit w ok.2).and ((pay_all hg hs C fit [w] (by simpa using ok.2)).and
      ((augmented_limit hg hs C fit [w]).eventually (lt_mem_nhds high))))).exists
  rw [st] at earned
  have diff : net g slope (m a.2) (o a.1) i [w] ≤ b+c*width i w.1 w.2 ^ 2 := by
    simp only [net,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact sub_le_comm.mp earned
  have sq := pow_le_pow_left₀ (abs_nonneg _) half 2
  rw [sq_abs,← Real.exp_nat_mul] at sq
  apply large.not_ge
  apply (product_refund _ fit [w] (by simpa using And.intro ok.2 ok.1.2.1)).trans
  apply (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  push_cast
  linarith only [diff]

variable {P : Target} (F : Forest P) (b : Fin F.roots) (clock : Clock)

def allowance (i a : ℕ) := tick (i+a) * F.rankAt b clock i a

theorem allowance_sum (i : ℕ) : Summable (allowance F b clock i) :=
  F.rank_series b clock i

theorem allowance_nn (i a : ℕ) : 0 ≤ allowance F b clock i a :=
  mul_nonneg (tick_pos _).le (Nat.cast_nonneg _)

theorem combine_strips (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {D c : ℝ}
    (pay : ∀ w : ℕ × ℕ, window C.law i w.1 w.2 → 8 ≤ w.2 →
      ∃ᶠ a in nested, geometric i w -
        (D * allowance F b clock i w.1 + c * width i w.1 w.2 ^ 2) ≤
          strip g slope (m a.2) (o a.1) i w)
    (L : List (ℕ × ℕ)) (ord : Ordered L)
    (ok : ∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) :
    product (plusOne S.timeRead) i L ≤ Real.exp
      (2*D*(∑ a ∈ (L.map Prod.fst).toFinset, allowance F b clock i a) +
        (2*c-25/96)*bill i L) := by
  induction L with
  | nil => simp [bill,product]
  | cons w L ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
    have member := ok w List.mem_cons_self
    have tail := ih rest (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    have one := limit_strip hg hs C fit w member (pay w member.1 member.2)
    have distinct : w.1 ∉ (L.map Prod.fst).toFinset := by
      intro h
      obtain ⟨z,hz,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have := before z hz
      have := member.2
      omega
    have pos : 0 ≤ product (plusOne S.timeRead) i L := by
      unfold product
      apply List.prod_nonneg
      intro x hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      unfold factor zoomWeight
      positivity
    have eq : product (plusOne S.timeRead) i (w::L) =
        product (plusOne S.timeRead) i [w] * product (plusOne S.timeRead) i L := by
      simp [product]
    rw [eq,List.map_cons,List.toFinset_cons,Finset.sum_insert distinct]
    apply (mul_le_mul one tail pos (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [bill,List.map_cons,List.sum_cons]
    exact le_of_eq (by ring)

theorem strip_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {D c : ℝ} (dp : 0 ≤ D) (rate : c < 43/192)
    (pay : ∀ w : ℕ × ℕ, window C.law i w.1 w.2 → 8 ≤ w.2 →
      ∃ᶠ a in nested, geometric i w -
        (D * allowance F b clock i w.1 + c * width i w.1 w.2 ^ 2) ≤
          strip g slope (m a.2) (o a.1) i w) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  have paid : BddAbove (Set.range (costAt C.law i)) := by
    by_contra miss
    have rate' : 2*c-25/96 < 3/16 := by linarith
    obtain ⟨L,ord,ok,large⟩ := forced_augmented hg hs C fit rate' miss
      (2*D*(∑' a, allowance F b clock i a)+1)
    have upper := combine_strips F b clock hg hs C fit pay L ord ok
    have sumle := (allowance_sum F b clock i).sum_le_tsum
      (L.map Prod.fst).toFinset (fun a _ => allowance_nn F b clock i a)
    have strict : product (plusOne S.timeRead) i L <
        Real.exp (2*D*(∑' a, allowance F b clock i a)+1+(2*c-25/96)*bill i L) := by
      apply lt_of_le_of_lt upper
      apply Real.exp_lt_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left sumle (by positivity : 0 ≤ 2*D)]
    obtain ⟨_,lo,hi⟩ := (large.and ((augmented_limit hg hs C fit L).eventually
      (gt_mem_nhds strict))).exists
    exact lo.not_ge hi.le
  have out := (Transport.adaptive_complete hg hs C fit).mp ((Transport.adaptive_iff C fit).mp paid)
  exact ⟨(anchor_iff hg hs S.pair.axial S.pair.spectral).mpr out.2.2.2.1,out⟩

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
