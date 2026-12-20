import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonStripTransfer

/-! # The ordered limit of the two-plane response

At fixed positive endpoints the first exit fraction tends to zero.
Reflection positivity then controls all the nonlinear remainders on the
strip at once. This comparison also applies when the limiting trace vanishes.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_limit)
open UV.Recut UV.Recut.SpectralBalance
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {N p l r i : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}

theorem interval_lower (hs : 0 < slope) (low : 1 ≤ l) (le : l ≤ r)
    (hi : 2*r+1 ≤ (p+1)*(N+2)) :
    (1-hazard g slope N p l) *
      (Real.log (remain g slope N p l) - Real.log (remain g slope N p r)) ≤
        ∑ q ∈ Finset.Ico l r, hazard g slope N p q := by
  have mono (q : ℕ) (lq : l ≤ q) (qr : q < r) :
      hazard g slope N p q ≤ hazard g slope N p l := by
    induction q,lq using Nat.le_induction with
    | base => exact le_rfl
    | succ q h ih => exact (hazard_step hs (low.trans h) (by omega)).trans (ih (by omega))
  have each (q : ℕ) (hq : q ∈ Finset.Ico l r) :
      (1-hazard g slope N p l) *
        (Real.log (remain g slope N p q) - Real.log (remain g slope N p (q+1))) ≤
        hazard g slope N p q := by
    obtain ⟨lq,qr⟩ := Finset.mem_Ico.mp hq
    let Y := remain g slope N p
    have u : 0 < Y q := remain_pos hs (low.trans lq) (by omega)
    have v : 0 < Y (q+1) := remain_pos hs (by omega) (by omega)
    have vu : Y (q+1) ≤ Y q :=
      add_le_add le_rfl (read_order hs.le N p (low.trans lq) (Nat.le_succ _) (by omega)).2
    have lg := Real.log_le_sub_one_of_pos (div_pos u v)
    rw [Real.log_div u.ne' v.ne'] at lg
    have nn := sub_nonneg.mpr (Real.log_le_log v vu)
    apply (mul_le_mul_of_nonneg_right (sub_le_sub_left (mono q lq qr) 1) nn).trans
    have e : 1-hazard g slope N p q = Y (q+1) / Y q := by
      change 1-(Y q-Y (q+1))/Y q = _
      rw [sub_div,div_self u.ne',sub_sub_cancel]
    rw [e]
    apply (mul_le_mul_of_nonneg_left lg (div_pos v u).le).trans_eq
    change _ = (Y q-Y (q+1))/Y q
    field_simp
  have h := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at h
  have telescope (n : ℕ) (ln : l ≤ n) :
      (∑ q ∈ Finset.Ico l n, (Real.log (remain g slope N p q) -
        Real.log (remain g slope N p (q+1)))) =
      Real.log (remain g slope N p l) - Real.log (remain g slope N p n) := by
    induction n,ln using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ico_succ_top hn,ih]; ring
  rwa [telescope r le] at h

theorem first_small (_C : Record A W S row base rows) (hs : 0 < slope)
    {s : ℝ} (sp : 0 < s) (sm : s < 1) :
    Tendsto (fun a : ℕ × ℕ => hazard g slope (m a.2) (o a.1) (oddScale s (m a.2)))
      nested (𝓝 0) := by
  have L := S.pair.axial
  have x := UV.fixed L sp sm
  have y : Tendsto (fun a : ℕ × ℕ =>
      read g slope (m a.2) (o a.1) (2*(oddScale s (m a.2)+1)+1))
      nested (𝓝 (S.timeRead s)) := by
    apply nested_limit (X := fun i j => read g slope (m j) (o i) (2*(oddScale s (m j)+1)+1))
      (Y := fun i => X (o i) s) _ (L.volume s sp)
    have far : Tendsto (fun n : ℕ => (m n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop)
    have step : Tendsto (fun n : ℕ => (2:ℝ)/((m n:ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop far
    apply Eventually.of_forall
    intro k
    apply L.mesh (o k) s ⟨sp,by linarith [Nat.cast_nonneg (α := ℝ) (o k)]⟩
      (fun n => oddScale s (m n)+1)
    have lim := ((oddScale_tendsto sp.le).comp hm.tendsto_atTop).add step
    rw [add_zero] at lim
    apply lim.congr
    intro n
    simp only [Function.comp_apply,oddTraceTime]
    push_cast
    ring
  have pos := (limit_order L hs sp le_rfl).1
  have lim := (((x.const_add 1).sub (y.const_add 1))).div (x.const_add 1)
    (by linarith : 1+S.timeRead s ≠ 0)
  rw [sub_self,zero_div] at lim
  exact lim

def logRatio (G : ℝ → ℝ) (i : ℕ) (w : ℕ × ℕ) :=
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  Real.log (1+G (radius n)) - Real.log (1+G (middle j n))

theorem strip_limit (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    Tendsto (fun a : ℕ × ℕ => strip g slope (m a.2) (o a.1) i w)
      nested (𝓝 (logRatio S.timeRead i w)) := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : j ≤ n := by unfold j n; omega
  have sm : middle j n ≤ traceRadius := by
    unfold middle
    linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
  have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  have x := (UV.fixed S.pair.axial (radius_positive n) (small.trans_lt radius_lt)).const_add 1
  have y := (UV.fixed S.pair.axial mp (sm.trans_lt radius_lt)).const_add 1
  have xp := (limit_order S.pair.axial hs (radius_positive n) le_rfl).1
  have yp := (limit_order S.pair.axial hs mp le_rfl).1
  have right := (x.log (by linarith)).sub (y.log (by linarith))
  have left := ((first_small C hs (radius_positive n)
    (small.trans_lt radius_lt)).const_sub 1).mul right
  rw [sub_zero,one_mul] at left
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
  · filter_upwards [strip_value hs C fit w long,pair_eventually S.pair.axial small 1] with a e ord
    rw [e]
    exact interval_lower hs (ord.1.trans (odd_mono (radius_anti (Nat.le_succ n))))
      (odd_mono (by unfold middle; linarith only [radius_anti le]))
      ((address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  · filter_upwards [strip_value hs C fit w long,pair_eventually S.pair.axial small 1] with a e ord
    rw [e]
    exact interval_charge hs (ord.1.trans (odd_mono (radius_anti (Nat.le_succ n))))
      (odd_mono (by unfold middle; linarith only [radius_anti le]))
      ((address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

theorem plane_limit (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    Tendsto (fun a : ℕ × ℕ =>
      ∫ U, packet g slope (m a.2) (o a.1) i [w] U ∂law g slope (m a.2) (o a.1))
      nested (𝓝 (logRatio S.timeRead i w)) :=
  (strip_limit hs C fit w long).congr' (strip_on_planes hs C fit w long)

theorem anchor_of_response (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (w : ℕ × ℕ) (long : 8 ≤ w.2) {δ : ℝ} (dp : 0 < δ)
    (seen : ∃ᶠ a in nested, δ ≤ strip g slope (m a.2) (o a.1) i w) :
    anchored g slope m o := by
  apply (anchor_iff hg hs S.pair.axial S.pair.spectral).mpr
  intro z
  have e := strip_limit hs C fit w long
  obtain ⟨_,_,_,_,law,_⟩ := S.pair.spectral
  have flat (t : ℝ) (p : 0 < t) : S.timeRead t = 0 := by
    rw [law _ p,z]; simp [energyRead]
  have zero : logRatio S.timeRead i w = 0 := by
    simp only [logRatio,middle,flat _ (radius_positive _),
      flat _ (add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))),sub_self]
  rw [zero] at e
  obtain ⟨_,high,low⟩ := (seen.and_eventually (e.eventually (gt_mem_nhds dp))).exists
  exact low.not_ge high

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
