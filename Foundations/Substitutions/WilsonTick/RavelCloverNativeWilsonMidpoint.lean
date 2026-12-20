import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonVacuumProduct
/-! # The geometric part of each disjoint Wilson comparison -/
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

/-- Two spatial Jacobians and two entropy factors. -/
theorem entropy_split (r : ℝ) :
    zoomWeight r = r^6 * Real.negMulLog r ^ 2 := by
  rw [zoomWeight,Real.negMulLog,Real.log_inv]
  ring

theorem entropy_middle {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (xl : x ≤ 1) (yl : y ≤ 1) :
    Real.negMulLog x * Real.negMulLog y ≤ Real.negMulLog (x/2+y/2)^2 := by
  have h := Real.concaveOn_negMulLog.2 (show x ∈ Ici (0:ℝ) from xp.le)
    (show y ∈ Ici (0:ℝ) from yp.le) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,one_div,inv_mul_eq_div] at h
  have p := Real.negMulLog_nonneg xp.le xl
  have q := Real.negMulLog_nonneg yp.le yl
  have sqle := pow_le_pow_left₀ (by positivity : 0 ≤ Real.negMulLog x/2+Real.negMulLog y/2) h 2
  linarith only [sqle,sq_nonneg (Real.negMulLog x - Real.negMulLog y)]

theorem geometric_refund {x y : ℝ} (xp : 0 < x) (yp : 0 < y) (xl : x < 1) (yl : y < 1) :
    zoomWeight x * zoomWeight y / zoomWeight (x/2+y/2)^2 ≤
      Real.exp (-(6 * ((x-y)/(x+y))^2)) := by
  let t := x/2 + y/2
  have tp : 0 < t := by unfold t; positivity
  have tl : t < 1 := by unfold t; linarith
  have r : x*y/t^2 = 1-((x-y)/(x+y))^2 := by
    rw [show t=(x+y)/2 by unfold t; ring]
    field_simp
    ring
  have e : x*y/t^2 ≤ Real.exp (-((x-y)/(x+y))^2) := by
    rw [r]; linarith only [Real.add_one_le_exp (-((x-y)/(x+y))^2)]
  have ee := pow_le_pow_left₀ (by positivity : 0 ≤ x*y/t^2) e 6
  rw [← Real.exp_nat_mul] at ee
  push_cast at ee
  rw [mul_neg] at ee
  apply le_trans _ ee
  apply (div_le_iff₀ (pow_pos (zoomWeight_pos tp tl) 2)).mpr
  have b := pow_le_pow_left₀ (mul_nonneg (Real.negMulLog_nonneg xp.le xl.le)
    (Real.negMulLog_nonneg yp.le yl.le)) (entropy_middle xp yp xl.le yl.le) 2
  simp only [entropy_split]
  change x^6 * _ * (y^6 * _) ≤ (x*y/t^2)^6 * (t^6 * Real.negMulLog t ^ 2)^2
  calc
    _ = (x*y)^6 * (Real.negMulLog x * Real.negMulLog y)^2 := by ring
    _ ≤ (x*y)^6 * (Real.negMulLog t^2)^2 := mul_le_mul_of_nonneg_left b (by positivity)
    _ = _ := by field_simp

theorem radius_ratio (j n : ℕ) :
    (radius j - radius n)/(radius j + radius n) =
      ((n:ℝ)-j)/((n:ℝ)+j+2) := by
  unfold radius
  field_simp
  ring

theorem refund_width {a d : ℕ} (long : 8 ≤ d) (cap : d ≤ i+a+1) :
    let j := i+a+1
    let n := i+(a+d-2)
    25/96 * width i a d ^ 2 ≤ 6*((radius j-radius n)/(radius j+radius n))^2 := by
  let j := i+a+1
  let n := i+(a+d-2)
  have l : 5*(d:ℝ)+8*j ≤ 8*n := by
    exact_mod_cast (show 5*d+8*j ≤ 8*n by unfold j n; omega)
  have h : (n:ℝ)+j+2 ≤ 3*((↑(i+a:ℕ):ℝ)+1) := by
    exact_mod_cast (show n+j+2 ≤ 3*(i+a+1) by unfold j n; omega)
  have cmp : 5/24 * width i a d ≤ ((n:ℝ)-j)/((n:ℝ)+j+2) := by
    rw [width,radius,← div_eq_mul_inv,← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (↑(i+a:ℕ):ℝ)+1)]
  have nn := (width_clock cap).1
  dsimp only
  rw [radius_ratio]
  change _ ≤ 6*(((n:ℝ)-j)/((n:ℝ)+j+2))^2
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 5/24 * width i a d) cmp 2]

def halfRatio (R : ℝ → ℝ) (j n : ℕ) :=
  let t := radius j / 2 + radius n / 2
  zoomWeight t * R t / (zoomWeight (radius n) * R (radius n))

def halfProduct (R : ℝ → ℝ) (i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map fun w => halfRatio R (i+w.1+1) (i+(w.1+w.2-2))).prod

theorem factor_refund (R : ℝ → ℝ) (fit : radius i ≤ traceRadius)
    {a d : ℕ} (long : 8 ≤ d) (cap : d ≤ i+a+1) :
    let j := i+a+1
    let n := i+(a+d-2)
    factor R j n ≤ Real.exp (-(25/96 * width i a d ^ 2)) * (halfRatio R j n)^2 := by
  let j := i+a+1
  let n := i+(a+d-2)
  let t := radius j/2 + radius n/2
  have x := (radius_anti (show i ≤ j by unfold j; omega)).trans_lt (fit.trans_lt radius_lt)
  have y := (radius_anti (show i ≤ n by unfold n; omega)).trans_lt (fit.trans_lt radius_lt)
  have tp : 0 < t := add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))
  have wt := zoomWeight_pos tp (by unfold t; linarith)
  have wy := zoomWeight_pos (radius_positive _) y
  have estimate := (geometric_refund (radius_positive j) (radius_positive n) x y).trans
    (Real.exp_le_exp.mpr (neg_le_neg (refund_width long cap)))
  apply le_trans _ (mul_le_mul_of_nonneg_right estimate (sq_nonneg (halfRatio R j n)))
  change factor R j n ≤ zoomWeight (radius j)*zoomWeight (radius n) / zoomWeight t^2 *
    (zoomWeight t * R t / (zoomWeight (radius n) * R (radius n)))^2
  unfold factor
  by_cases z : R (radius n) = 0
  · simp [z]
  change zoomWeight (radius j) * R t ^ 2 / _ ≤ _
  exact le_of_eq (by field_simp)

theorem product_refund (R : ℝ → ℝ) (fit : radius i ≤ traceRadius)
    (L : List (ℕ × ℕ)) (ok : ∀ w ∈ L, 8 ≤ w.2 ∧ w.2 ≤ i+w.1+1) :
    product R i L ≤ Real.exp (-(25/96 * bill i L)) * (halfProduct R i L)^2 := by
  induction L with
  | nil => simp [product,halfProduct,bill]
  | cons w L ih =>
    obtain ⟨long,cap⟩ := ok w List.mem_cons_self
    have step := factor_refund R fit long cap
    have tail := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    have nn : 0 ≤ factor R (i+w.1+1) (i+(w.1+w.2-2)) := by
      unfold factor zoomWeight
      positivity
    simp only [bill,product,halfProduct,List.map_cons,List.prod_cons,List.sum_cons,
      mul_add (25/96:ℝ),neg_add,Real.exp_add,mul_pow]
    apply le_trans (mul_le_mul_of_nonneg_left tail nn)
    apply le_trans (mul_le_mul_of_nonneg_right step (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    exact le_of_eq (by unfold halfProduct bill; ring)

theorem half_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B c : ℝ} (rate : c < 43/192)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, |halfProduct (augmented g slope (m a.2) (o a.1)) i L| ≤
        Real.exp (B + c * bill i L)) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  apply augmented_transfer hg hs C fit (B := 2*B) (c := 2*c-25/96) (by linarith)
  intro L ord ok
  apply (bound L ord ok).mono
  intro a h
  apply (product_refund _ fit L (fun w hw => ⟨(ok w hw).2,(ok w hw).1.2.1⟩)).trans
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,← Real.exp_nat_mul] at sq
  apply (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by push_cast; ring))

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
