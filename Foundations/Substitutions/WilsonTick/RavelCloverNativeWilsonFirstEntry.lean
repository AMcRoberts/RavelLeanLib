import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonPisotPlanes

/-! # Splitting the actual signed strip charge at Pisot first entry

Use the same fractional cells for the geometric and conditional terms.
Only the residual after the last purchased block may be omitted.
The block depth is fixed before passing to either Wilson limit.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {N p i l r : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target}

structure Block (P : Target) where
  K : ℕ
  θ : ℝ
  kp : 0 < K
  nn : 0 ≤ θ
  lt : θ < 1
  shrink : ∀ (F : Forest P) (b : Fin F.roots) d, fraction F b (d*K) ≤ θ^d

def block (P : Target) : Block P := by
  let e := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  let K := e.choose
  let θ := e.choose_spec.choose
  have h := e.choose_spec.choose_spec
  refine ⟨K,θ,h.1,h.2.1,h.2.2.1,?_⟩
  intro F b d
  apply (div_le_iff₀ (F.root_pos b)).mpr
  apply (div_le_iff₀ (pow_pos (zero_lt_one.trans P.pisot.2.1) (d*K))).mpr
  exact (h.2.2.2 _ (F.realized b) d).trans_eq (by ring)

namespace Block
variable (B : Block P) (F : Forest P) (b : Fin F.roots)

def clock : Clock :=
  let f := fun d => d * B.K
  have strict : StrictMono f := fun _ _ h => Nat.mul_lt_mul_of_pos_right h B.kp
  ⟨f,Nat.zero_mul _,strict.monotone,strict.tendsto_atTop⟩

def u (d : ℕ) := fraction F b (d*B.K)

theorem range_u (d : ℕ) : B.u F b d ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (F.live_nn b _) (F.root_pos b).le,
    (B.shrink F b d).trans (pow_le_one₀ B.nn B.lt.le)⟩

theorem u_zero (nc : ¬ coincident (F.seed b)) : B.u F b 0 = 1 := by
  simp [u,fraction,Forest.liveWidth,unmatchedWidth,wordIter,unmatchedWeight,nc,(F.root_pos b).ne']

theorem release (d : ℕ) :
    B.u F b d - B.u F b (d+1) = F.released b B.clock d := by
  unfold u fraction Forest.released
  rw [sub_div]
  rfl

def portion (l r d q : ℕ) :=
  share l r (B.u F b d) q - share l r (B.u F b (d+1)) q

theorem portion_nn (lr : l ≤ r) (d q : ℕ) : 0 ≤ B.portion F b l r d q := by
  have mono : B.u F b (d+1) ≤ B.u F b d :=
    sub_nonneg.mp ((B.release F b d).symm ▸ F.released_nn b B.clock d)
  have diff := sub_nonneg.mpr (show (l:ℝ) ≤ r by exact_mod_cast lr)
  apply sub_nonneg.mpr
  unfold share
  gcongr

theorem portion_size (lr : l ≤ r) (d : ℕ) :
    ∑ q ∈ Finset.Ico l r, B.portion F b l r d q =
      ((r-l:ℕ):ℝ) * F.released b B.clock d := by
  simp only [portion,Finset.sum_sub_distrib]
  rw [share_sum lr (B.range_u F b d).1 (B.range_u F b d).2,
    share_sum lr (B.range_u F b (d+1)).1 (B.range_u F b (d+1)).2,
    ← mul_sub,B.release]

def left (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) (d : ℕ) :=
  leftOn F b (d*B.K) g slope N p i w

def firstCharge (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (w : ℕ × ℕ) (d : ℕ) :=
  F.released b B.clock d * geometric i w -
    (B.left F b g slope N p i w d - B.left F b g slope N p i w (d+1))

theorem first_integral (low : 2 ≤ l) (high : 2*r+1 ≤ (p+1)*(N+2)) (d : ℕ) :
    (∫ U, residual g slope N p l r (B.u F b d) U ∂law g slope N p) -
    (∫ U, residual g slope N p l r (B.u F b (d+1)) U ∂law g slope N p) =
    ∑ q ∈ Finset.Ico l r, B.portion F b l r d q * hazard g slope N p q := by
  rw [residual_integral _ _ low high,residual_integral _ _ low high]
  simp only [unpaidPart,portion,sub_mul,Finset.sum_sub_distrib]

theorem left_exact (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested,
      let R := B.left F b g slope (m a.2) (o a.1) i w
      R 0 = strip g slope (m a.2) (o a.1) i w ∧
      ∀ d : ℕ, 0 ≤ R d ∧ R d ≤ B.u F b d * R 0 := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : j ≤ n := by unfold j n; omega
  have sm : middle j n ≤ traceRadius := by
    unfold middle
    linarith only [radius_anti le,(radius_anti (show i ≤ j by unfold j; omega)).trans fit]
  have mp : 0 < middle j n := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have small := (radius_anti (show i ≤ n by unfold n; omega)).trans fit
  filter_upwards [pair_eventually S.pair.axial small 2,strip_value hs C fit w long] with a ord row
  let l := oddScale (radius n) (m a.2)
  let r := oddScale (middle j n) (m a.2)
  have low : 2 ≤ l := ord.1.trans (odd_mono (radius_anti (Nat.le_succ n)))
  have lr : l ≤ r := odd_mono (by unfold middle; linarith only [radius_anti le])
  have hi : 2*r+1 ≤ (o a.1+1)*(m a.2+2) :=
    (address_fit mp sm).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  let R := B.left F b g slope (m a.2) (o a.1) i w
  have eq (d) : R d = unpaidPart g slope (m a.2) (o a.1) l r (B.u F b d) :=
    residual_integral _ _ low hi _
  have total : R 0 = ∑ q ∈ Finset.Ico l r, hazard g slope (m a.2) (o a.1) q := by
    rw [eq,B.u_zero F b nc,unpaidPart]
    refine Finset.sum_congr rfl fun q h => ?_
    have hq : (l:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Ico.mp h).1
    have one : share l r 1 q = 1 := by
      unfold share
      exact min_eq_left (le_max_of_le_right (by linarith))
    rw [one,one_mul]
  refine ⟨total.trans row.symm,fun d => ?_⟩
  have cmp := tail_comparison (g := g) hs (by omega : 1 ≤ l) lr hi
    (B.range_u F b d).1 (B.range_u F b d).2
  change 0 ≤ R d ∧ R d ≤ B.u F b d * R 0
  rw [total,eq]
  exact cmp

theorem left_facts (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested,
      let R := B.left F b g slope (m a.2) (o a.1) i w
      R 0 = strip g slope (m a.2) (o a.1) i w ∧
      ∀ d : ℕ, 0 ≤ R d ∧ R d ≤ B.θ^d * R 0 := by
  filter_upwards [B.left_exact F b hs C fit nc w long] with a h
  exact ⟨h.1,fun d => ⟨(h.2 d).1,(h.2 d).2.trans
    (mul_le_mul_of_nonneg_right (B.shrink F b d) (h.2 0).1)⟩⟩

/-- The signed contribution of all matched cells plus exactly one tail. -/
theorem telescope (nc : ¬ coincident (F.seed b)) (g : GaugeGroup) (slope : ℝ)
    (N p i : ℕ) (w : ℕ × ℕ) (d : ℕ) :
    let R := B.left F b g slope N p i w
    (∑ k ∈ Finset.range d, B.firstCharge F b g slope N p i w k) =
      (1-B.u F b d) * geometric i w - (R 0 - R d) := by
  dsimp only
  simp only [firstCharge,← B.release F b,Finset.sum_sub_distrib,← Finset.sum_mul]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.sum_range_sub' (B.u F b),Finset.sum_range_sub' (B.left F b g slope N p i w),
    B.u_zero F b nc]

def stopAt (i : ℕ) (w : ℕ × ℕ) :=
  let ex : ∃ d : ℕ, B.θ^d * |geometric i w| < tick (i+w.1) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one B.nn B.lt).mul_const |geometric i w|).eventually
      (gt_mem_nhds (by rw [zero_mul]; exact tick_pos _)) |>.exists
  Nat.find ex

theorem small_tail (i : ℕ) (w : ℕ × ℕ) :
    B.u F b (B.stopAt i w) * geometric i w ≤ tick (i+w.1) := by
  unfold stopAt
  let ex := ((tendsto_pow_atTop_nhds_zero_of_lt_one B.nn B.lt).mul_const |geometric i w|).eventually
      (gt_mem_nhds (show 0 * |geometric i w| < tick (i+w.1) by rw [zero_mul]; exact tick_pos _)) |>.exists
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (B.range_u F b (Nat.find ex)).1).trans
    ((mul_le_mul_of_nonneg_right (B.shrink F b _) (abs_nonneg _)).trans (Nat.find_spec ex).le)

/-- No Wilson bound is needed to omit the remaining geometric charge
at the first depth picked by Pisot contraction. -/
theorem net_upper (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (w : ℕ × ℕ) (long : 8 ≤ w.2) :
    ∀ᶠ a in nested,
      geometric i w - strip g slope (m a.2) (o a.1) i w ≤
        (∑ d ∈ Finset.range (B.stopAt i w),
          B.firstCharge F b g slope (m a.2) (o a.1) i w d) + tick (i+w.1) := by
  filter_upwards [B.left_facts F b hs C fit nc w long] with a h
  rw [B.telescope F b nc]
  dsimp only at h ⊢
  linarith only [h.1,(h.2 (B.stopAt i w)).1,B.small_tail F b i w]

/-- The finite cohorts of one window share one grid. Different windows
may use different frequent sets of grids. -/
theorem transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) (clock : Clock)
    (init : traceRadius ≤ F.released b clock 0)
    {D c : ℝ} (dp : 0 ≤ D) (cp : 0 ≤ c) (rate : c < 43/192)
    (charge : ∀ w : ℕ × ℕ, window C.law i w.1 w.2 → 8 ≤ w.2 →
      ∃ᶠ a in nested, ∀ d < B.stopAt i w,
        B.firstCharge F b g slope (m a.2) (o a.1) i w d ≤
          F.released b B.clock d *
          (D * allowance F b clock i w.1 + c * width i w.1 w.2 ^ 2)) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  apply strip_transfer F b clock hg hs C fit (D := D+1) (by positivity) rate
  intro w win long
  apply ((charge w win long).and_eventually (B.net_upper F b hs C fit nc w long)).mono
  rintro a ⟨bins,whole⟩
  have mass : ∑ d ∈ Finset.range (B.stopAt i w), F.released b B.clock d ≤ 1 := by
    simp_rw [← B.release F b]
    rw [Finset.sum_range_sub' (B.u F b),B.u_zero F b nc]
    exact sub_le_self _ (B.range_u F b _).1
  have sum := Finset.sum_le_sum (s := Finset.range (B.stopAt i w))
    (fun d h => bins d (Finset.mem_range.mp h))
  rw [← Finset.sum_mul] at sum
  have nn := allowance_nn F b clock i w.1
  have cmp := sum.trans (mul_le_of_le_one_left (by positivity) mass)
  have one : tick (i+w.1) ≤ allowance F b clock i w.1 :=
    le_mul_of_one_le_right (tick_pos _).le
      (by exact_mod_cast (show 1 ≤ F.rankAt b clock i w.1 from F.rank_pos b clock fit init w.1))
  linarith only [one,cmp,whole]

end Block
end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
