import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonProjection

/-! # A simultaneous raw Wilson product for separated observation intervals -/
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

def factor (R : ℝ → ℝ) (j n : ℕ) :=
  zoomWeight (radius j) * R (radius j/2 + radius n/2)^2 /
    (zoomWeight (radius n) * R (radius n)^2)

def product (R : ℝ → ℝ) (i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map fun w => factor R (i+w.1+1) (i+(w.1+w.2-2))).prod

def grid (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t : ℝ) :=
  raw g slope N p (oddAddress N t)

theorem scale_cancel (R : ℝ → ℝ) {c : ℝ} (pos : 0 < c) (L : List (ℕ × ℕ)) :
    product (fun t => c * R t) i L = product R i L := by
  have eq (j n : ℕ) : factor (fun t => c * R t) j n = factor R j n := by
    unfold factor
    rw [mul_pow,mul_pow,mul_left_comm (zoomWeight _),mul_left_comm (zoomWeight (radius n)),
      mul_div_mul_left _ _ (pow_pos pos 2).ne']
  simp only [product,eq]

theorem factor_eq (cut : HasEnergyCutoffs ρ) (nz : ρ ≠ 0)
    (p : radius j ≤ traceRadius) (q : radius n ≤ traceRadius) :
    factor (energyRead ρ) j n = Real.exp (projected ρ j n) := by
  have a := read_pos cut nz (radius_positive j)
  have b := read_pos cut nz (radius_positive n)
  have c := read_pos cut nz (add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n)))
  have h := zoomWeight_pos (radius_positive j) (p.trans_lt radius_lt)
  have k := zoomWeight_pos (radius_positive n) (q.trans_lt radius_lt)
  have pos : 0 < factor (energyRead ρ) j n := by unfold factor; positivity
  apply Real.log_injOn_pos (mem_Ioi.mpr pos) (mem_Ioi.mpr (Real.exp_pos _))
  rw [Real.log_exp]
  unfold factor projected logDrop tilt logOverlapLoss
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul h.ne' (pow_pos c 2).ne',Real.log_mul k.ne' (pow_pos b 2).ne',
    Real.log_pow,Real.log_pow,Real.log_mul h.ne' a.ne',Real.log_mul k.ne' b.ne']
  push_cast
  ring

theorem factor_limit (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0) (ij : i ≤ j) (in' : i ≤ n) :
    Tendsto (fun a => factor (UV.sample g slope m o a) j n) nested
      (𝓝 (Real.exp (projected S.spectrum j n))) := by
  obtain ⟨cut,_,_,_,law,_⟩ := S.pair.spectral
  have p := (radius_anti ij).trans fit
  have q := (radius_anti in').trans fit
  have mid := add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n))
  have small : radius j/2 + radius n/2 < 1 := by linarith only [p,q,radius_lt]
  have u := UV.fixed S.pair.axial mid small
  have v := UV.fixed S.pair.axial (radius_positive n) (q.trans_lt radius_lt)
  rw [law _ mid] at u
  rw [law _ (radius_positive n)] at v
  rw [← factor_eq cut nz p q]
  exact ((u.pow 2).const_mul _).div ((v.pow 2).const_mul _)
    (mul_pos (zoomWeight_pos (radius_positive n) (q.trans_lt radius_lt))
      (pow_pos (read_pos cut nz (radius_positive n)) 2)).ne'

theorem product_limit (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nz : S.spectrum ≠ 0) (L : List (ℕ × ℕ)) :
    Tendsto (fun a : ℕ × ℕ => product (grid g slope (m a.2) (o a.1)) i L)
      nested (𝓝 (Real.exp (projectionSum S.spectrum i L))) := by
  have lim : Tendsto (fun a => product (UV.sample g slope m o a) i L)
      nested (𝓝 (Real.exp (projectionSum S.spectrum i L))) := by
    induction L with
    | nil => simp [product,projectionSum]
    | cons w L ih =>
      simp only [projectionSum,List.map_cons,List.sum_cons,Real.exp_add]
      exact (factor_limit C fit nz (show i ≤ i+w.1+1 by omega)
        (show i ≤ i+(w.1+w.2-2) by omega)).mul ih
  apply lim.congr'
  filter_upwards [(hm.tendsto_atTop.comp nested_mesh).eventually (UV.regular_grid hg hs)]
    with a h
  exact scale_cancel (grid g slope (m a.2) (o a.1)) (pow_pos (h (o a.1)).1 2) L

/-- No separately calibrated normalization is needed. The anchor prevents
a product of zero readings from being mistaken for a bound. -/
theorem transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (baseRead : anchored g slope m o) {B : ℝ} (bp : 0 < B)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, product (grid g slope (m a.2) (o a.1)) i L ≤ B) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have nz := (anchor_iff hg hs S.pair.axial S.pair.spectral).mp baseRead
  apply projection_transfer hg hs C fit nz (D := Real.log B)
  intro L ord ok
  apply (Real.exp_le_exp).mp
  rw [Real.exp_log bp]
  by_contra! lt
  obtain ⟨_,a,b⟩ := ((bound L ord ok).and_eventually
    ((product_limit hg hs C fit nz L).eventually (lt_mem_nhds lt))).exists
  exact a.not_gt b

/-- The coefficient can approach 3/16 from below. The chosen list
consists of original unpaid windows and is selected before either limit.
The same list works on the entire filter tail. -/
theorem forced_growth (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nz : S.spectrum ≠ 0) {c : ℝ} (rate : c < 3/16)
    (unfunded : ¬ BddAbove (Set.range (costAt C.law i))) (B : ℝ) :
    ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      ∀ᶠ a in nested, Real.exp (B + c * bill i L) <
        product (grid g slope (m a.2) (o a.1)) i L := by
  obtain ⟨H,fam⟩ := selected_family C hs fit nz
  have pos : 0 < 3/16-c := by linarith
  obtain ⟨K,high⟩ : ∃ K, H + 6*(B/(3/16-c)) < costAt C.law i K := by
    by_contra! no
    exact unfunded ⟨_,by rintro _ ⟨k,rfl⟩; exact no k⟩
  obtain ⟨L,ord,ok,price,cost⟩ := fam K
  refine ⟨L,ord,fun w h => (ok w h).2,?_⟩
  have lt : B/(3/16-c) < bill i L := by linarith only [cost,high]
  have gap : B + c*bill i L < projectionSum S.spectrum i L := by
    linarith only [price,(div_lt_iff₀ pos).mp lt]
  exact (product_limit hg hs C fit nz L).eventually (lt_mem_nhds (Real.exp_lt_exp.mpr gap))

theorem growth_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (baseRead : anchored g slope m o) {B c : ℝ} (rate : c < 3/16)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, product (grid g slope (m a.2) (o a.1)) i L ≤
        Real.exp (B + c * bill i L)) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  have nz := (anchor_iff hg hs S.pair.axial S.pair.spectral).mp baseRead
  apply (Transport.adaptive_complete hg hs C fit).mp
  apply (Transport.adaptive_iff C fit).mp
  by_contra miss
  obtain ⟨L,ord,ok,large⟩ := forced_growth hg hs C fit nz rate miss B
  obtain ⟨_,low,high⟩ := ((bound L ord ok).and_eventually large).exists
  exact low.not_gt high

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
