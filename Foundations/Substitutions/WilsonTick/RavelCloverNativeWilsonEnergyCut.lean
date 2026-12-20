import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonEnergyEntry
import Foundations.Substitutions.WilsonTick.RavelEnergyCollar

/-! # A common energy cut for all selected height crossings

The vacuum is retained on the high side. The low-energy correction
has one telescoping upper bound over the entire disjoint family.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open UV.Recut UV.Recut.SpectralBalance GridProduct GridProduct.Block
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace EnergyEntry
variable {ρ : Measure ℝ} {s t R B : ℝ} {i : ℕ}

def correction (B x : ℝ) := Real.log (1+B/(1+x))

theorem correction_anti (bn : 0 ≤ B) {x y : ℝ} (xn : 0 ≤ x) (le : x ≤ y) :
    correction B y ≤ correction B x := by
  have yn := xn.trans le
  unfold correction
  apply Real.log_le_log (by positivity)
  gcongr

theorem compare (bn : 0 ≤ B) {u v x y : ℝ}
    (un : 0 ≤ u) (uv : u ≤ v) (ub : u ≤ B) (xn : 0 ≤ x) (xy : x ≤ y) :
    Real.log (1+(u+x)) - Real.log (1+(v+y)) ≤
      (Real.log (1+x) - Real.log (1+y)) + (correction B x - correction B y) := by
  have yn := xn.trans xy
  have vn := un.trans uv
  have e (z : ℝ) (zn : 0 ≤ z) :
      Real.log (1+z)+correction B z = Real.log (1+(B+z)) := by
    unfold correction
    rw [← Real.log_mul (by positivity) (by positivity),mul_add,mul_one,
      mul_div_cancel₀ _ (by positivity : 1+z ≠ 0)]
    ring_nf
  rw [show Real.log (1+x) - Real.log (1+y) + (correction B x - correction B y) =
     (Real.log (1+x)+correction B x)-(Real.log (1+y)+correction B y) by ring,
     e x xn,e y yn,← Real.log_div (by positivity) (by positivity),
     ← Real.log_div (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr xy),
    mul_le_mul_of_nonneg_left uv (by positivity : 0 ≤ 1+(B+x))]

theorem subread_order (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (sp : 0 < s) (st : s ≤ t) (J : Set ℝ) :
    (∫ E in J, Real.exp (-t*E) ∂ρ) ≤ ∫ E in J, Real.exp (-s*E) ∂ρ := by
  apply integral_mono_ae (energyRead_integrable cut (sp.trans_le st)).integrableOn
    (energyRead_integrable cut sp).integrableOn
  have nn : ∀ᵐ E : ℝ ∂ρ, 0 ≤ E := by
    apply ae_iff.mpr
    rw [show {E : ℝ | ¬ 0 ≤ E} = Iio 0 from Set.ext fun E => not_le]
    exact hn
  filter_upwards [ae_restrict_of_ae nn] with E pos
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg st) pos)

def account (ρ : Measure ℝ) (B R t : ℝ) := correction B (highRead ρ R t)

theorem account_order (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (bn : 0 ≤ B) (sp : 0 < s) (st : s ≤ t) :
    account ρ B R s ≤ account ρ B R t :=
  correction_anti bn (integral_nonneg fun _ => (Real.exp_pos _).le)
    (subread_order cut hn sp st (Ioi R))

theorem cut_drop (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (bn : 0 ≤ B) (cap : ∀ t, 0 < t → lowRead ρ R t ≤ B)
    (sp : 0 < s) (st : s ≤ t) :
    max 0 (height (energyRead ρ) t - height (energyRead ρ) s) ≤
      max 0 (height (highRead ρ R) t - height (highRead ρ R) s) +
        (account ρ B R t - account ρ B R s) := by
  have c := compare bn (u := lowRead ρ R t) (x := highRead ρ R t)
    (integral_nonneg fun _ => (Real.exp_pos _).le)
    (subread_order cut hn sp st (Iic R)) (cap t (sp.trans_le st))
    (integral_nonneg fun _ => (Real.exp_pos _).le)
    (subread_order cut hn sp st (Ioi R))
  apply max_le (add_nonneg (le_max_left _ _) (sub_nonneg.mpr (account_order cut hn bn sp st)))
  apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
  unfold height account
  rw [← split_read cut R (sp.trans_le st),← split_read cut R sp]
  unfold highRead lowRead at *
  linarith only [c]

theorem disjoint_cut (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    (bn : 0 ≤ B) (cap : ∀ t, 0 < t → lowRead ρ R t ≤ B)
    (L : List (ℕ × ℕ)) (ord : Ordered L) (long : ∀ w ∈ L, 8 ≤ w.2)
    (start : ℕ) (low : ∀ w ∈ L, start ≤ w.1) :
    (L.map (GridProduct.Block.drop (energyRead ρ) i)).sum ≤
      (L.map (GridProduct.Block.drop (highRead ρ R) i)).sum +
        account ρ B R (radius (i+start)) := by
  induction L generalizing start with
  | nil =>
    have nn : 0 ≤ highRead ρ R (radius (i+start)) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    simp only [List.map_nil,List.sum_nil,zero_add,account,correction]
    exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  | cons w L ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
    have len := long w List.mem_cons_self
    have beginAt := low w List.mem_cons_self
    have tail := ih rest (fun z hz => long z (List.mem_cons_of_mem _ hz)) (w.1+w.2) before
    let j := i+w.1+1
    let n := i+(w.1+w.2-2)
    have le := radius_anti (show j ≤ n by unfold j n; omega)
    have mid : radius n ≤ middle j n := by unfold middle; linarith
    have upper : middle j n ≤ radius (i+start) := by
      unfold middle
      linarith only [le,radius_anti (show i+start ≤ j by unfold j; omega)]
    have first := cut_drop cut hn bn cap (radius_positive n) mid
    have a := account_order (R := R) cut hn bn ((radius_positive n).trans_le mid) upper
    have b := account_order (R := R) cut hn bn (radius_positive (i+(w.1+w.2)))
      (radius_anti (show n ≤ i+(w.1+w.2) by unfold n; omega))
    change GridProduct.Block.drop (energyRead ρ) i w ≤
      GridProduct.Block.drop (highRead ρ R) i w + (account ρ B R (middle j n) -
        account ρ B R (radius n)) at first
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    linarith only [first,tail,a,b]

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target} (F : Forest P) (b : Fin F.roots)

theorem high_horizon (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) :
    ∃ H : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      costAt C.law i K ≤ H + 6 * bill i L ∧
      ∀ R s : ℝ, 0 < s →
        43/192 * bill i L ≤ radius i +
          (L.map (GridProduct.Block.drop (highRead S.spectrum R) i)).sum +
          account S.spectrum (Real.exp (s*R) * energyRead S.spectrum s) R (radius i) := by
  obtain ⟨cut,hn,_,_,law,_⟩ := S.pair.spectral
  obtain ⟨H,fam⟩ := crossing_horizon F b hg hs C fit nc
  refine ⟨H,fun K => ?_⟩
  obtain ⟨L,ord,ok,cost,low⟩ := fam K
  refine ⟨L,ord,ok,cost,fun R s sp => ?_⟩
  rw [add_assoc,← count_levels] at low
  have same : (L.map (GridProduct.Block.drop S.timeRead i)) =
      L.map (GridProduct.Block.drop (energyRead S.spectrum) i) := by
    refine List.map_congr_left fun w _ => ?_
    rw [drop_formula,drop_formula]
    simp only [logRatio,middle,law _ (radius_positive _),
      law _ (add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _)))]
  rw [same] at low
  have nn : 0 ≤ energyRead S.spectrum s :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have cmp := disjoint_cut (i := i) cut hn (mul_nonneg (Real.exp_pos _).le nn)
    (fun t tp => low_read_price cut hn sp tp R) L ord (fun w h => (ok w h).2.2)
    0 (fun _ _ => Nat.zero_le _)
  rw [Nat.add_zero] at cmp
  linarith only [low,cmp]


/-- Choose the comparison time reciprocal to the cutoff. This accounts
for the entire low band by its logarithmic volume, once per list. -/
theorem cut_cost (cap : TraceControlled ρ) (y : ℝ) (yp : 1 ≤ y) (t : ℝ) :
    let R := Real.exp y
    let s := Real.exp (-y)
    account ρ (Real.exp (s*R) * energyRead ρ s) R t ≤ Real.log 2 + 1 + 8*y := by
  let R := Real.exp y
  let s := Real.exp (-y)
  have sp : 0 < s := Real.exp_pos _
  have fit : s ≤ traceRadius := Real.exp_le_exp.mpr (neg_le_neg yp)
  have sr : s*R = 1 := by unfold s R; rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have nn : 0 ≤ energyRead ρ s := integral_nonneg fun _ => (Real.exp_pos _).le
  have high : 0 ≤ highRead ρ R t := integral_nonneg fun _ => (Real.exp_pos _).le
  have bound : energyRead ρ s ≤ Real.exp (8*y) := by
    rcases nn.eq_or_lt with z|p
    · exact z.symm.trans_le (Real.exp_pos _).le
    have h := log_bound cap p sp fit
    rw [Real.log_inv,show Real.log s = -y from Real.log_exp _,neg_neg] at h
    exact (Real.log_le_iff_le_exp p).mp h
  change Real.log (1 + Real.exp (s*R) * energyRead ρ s / (1+highRead ρ R t)) ≤ _
  rw [sr]
  have small := (div_le_self (mul_nonneg (Real.exp_pos 1).le nn)
    (le_add_of_nonneg_right high)).trans (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [← Real.exp_add] at small
  have pos := Real.one_le_exp_iff.mpr (show 0 ≤ 1+8*y by linarith)
  apply le_trans (b := Real.log (2 * Real.exp (1+8*y)))
  · exact Real.log_le_log (by positivity) (by linarith only [small,pos])
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,add_assoc]

def tailCharge (ρ : Measure ℝ) (i : ℕ) (L : List (ℕ × ℕ)) (a : ℝ) :=
  let R := Real.exp (1 + a * bill i L)
  (L.map (GridProduct.Block.drop (highRead ρ R) i)).sum

theorem moving_horizon (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) :
    ∃ H : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      costAt C.law i K ≤ H + 6 * bill i L ∧
      ∀ a ≥ (0:ℝ), (43/192 - 8*a)*bill i L ≤
        radius i + Real.log 2 + 9 + tailCharge S.spectrum i L a := by
  obtain ⟨H,fam⟩ := high_horizon F b hg hs C fit nc
  obtain ⟨_,_,_,_,_,cap,_⟩ := S.pair.spectral
  refine ⟨H,fun K => ?_⟩
  obtain ⟨L,ord,ok,cost,h⟩ := fam K
  refine ⟨L,ord,ok,cost,fun a an => ?_⟩
  have bn : 0 ≤ bill i L := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  let y := 1+a*bill i L
  have yp : 1 ≤ y := le_add_of_nonneg_right (mul_nonneg an bn)
  have high := h (Real.exp y) (Real.exp (-y)) (Real.exp_pos _)
  have low := cut_cost (ρ := S.spectrum) cap y yp (radius i)
  dsimp only [tailCharge] at low ⊢
  unfold y at high low
  linarith only [high,low]

theorem tail_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {a D c : ℝ} (an : 0 ≤ a)
    (rate : c + 8*a < 43/192)
    (high : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      tailCharge S.spectrum i L a ≤ D + c*bill i L) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  obtain ⟨H,fam⟩ := moving_horizon F b hg hs C fit nc
  have paid : BddAbove (range (costAt C.law i)) := by
    refine ⟨H + 6*((radius i+Real.log 2+9+D)/(43/192-(c+8*a))),?_⟩
    rintro _ ⟨K,rfl⟩
    obtain ⟨L,ord,ok,cost,h⟩ := fam K
    apply cost.trans
    gcongr
    apply (le_div_iff₀ (sub_pos.mpr rate)).mpr
    linarith only [h a an,high L ord (fun w hw => (ok w hw).2)]
  have out := (Transport.adaptive_complete hg hs C fit).mp ((Transport.adaptive_iff C fit).mp paid)
  exact ⟨(anchor_iff hg hs S.pair.axial S.pair.spectral).mpr out.2.2.2.1,out⟩

/-- High-energy readings decay exponentially across each window gap at rate `R`. -/
theorem high_read_drop (cut : HasEnergyCutoffs ρ) {w : ℕ × ℕ} (long : 8 ≤ w.2)
    (R : ℝ) :
    let j := i+w.1+1
    let n := i+(w.1+w.2-2)
    highRead ρ R (middle j n) ≤
      Real.exp (-(middle j n - radius n) * R) * highRead ρ R (radius n) := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  have le : radius n ≤ middle j n := by
    unfold middle
    have hjn : j ≤ n := by unfold j n; omega
    linarith [radius_anti hjn]
  have hp : 0 < radius n := radius_positive n
  have hm : 0 < middle j n := hp.trans_le le
  unfold highRead
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_mono_on (energyRead_integrable cut hm).integrableOn
    ((energyRead_integrable cut hp).const_mul _).integrableOn measurableSet_Ioi
  intro E hE
  change R < E at hE
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

/-- If the waiting series diverges then the high-energy tail charge must exceed
every linear budget below `(43/192 - 8*a) * bill i L`. -/
theorem tail_alternative (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b))
    (fail : ¬ Summable (fun k => tick (i+k)*count C.law i k)) :
    ∀ {a D c : ℝ}, 0 ≤ a → c + 8*a < 43/192 →
      ∃ L : List (ℕ × ℕ), Ordered L ∧
        (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
        D + c * bill i L < tailCharge S.spectrum i L a := by
  intro a D c an rate
  by_contra! h
  exact fail (tail_transfer F b hg hs C fit nc an rate h).2.1

/-- Quantitative lower bound on `logRatio (highRead ρ R) i w` from exponential
decay across the window gap. -/
theorem high_logRatio_lower (cut : HasEnergyCutoffs ρ) {w : ℕ × ℕ} (long : 8 ≤ w.2)
    (R : ℝ) :
    let j := i+w.1+1
    let n := i+(w.1+w.2-2)
    let H := highRead ρ R (radius n)
    let α := Real.exp (-(middle j n - radius n) * R)
    Real.log ((1 + H) / (1 + α * H)) ≤ logRatio (highRead ρ R) i w := by
  let j := i+w.1+1
  let n := i+(w.1+w.2-2)
  let H := highRead ρ R (radius n)
  let α := Real.exp (-(middle j n - radius n) * R)
  have hdrop := high_read_drop (i := i) cut long R
  have hn : 0 ≤ H := integral_nonneg fun _ => (Real.exp_pos _).le
  have hm : 0 ≤ highRead ρ R (middle j n) := integral_nonneg fun _ => (Real.exp_pos _).le
  have hα : 0 ≤ α := (Real.exp_pos _).le
  unfold logRatio
  dsimp only
  rw [← Real.log_div (by linarith) (by linarith)]
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- Once `highRead ρ R (radius n)` clears the exponential gap threshold,
the high-energy drop on window `w` vanishes identically. -/
theorem high_drop_zero_of_large (cut : HasEnergyCutoffs ρ) {w : ℕ × ℕ} (long : 8 ≤ w.2)
    (R : ℝ)
    (large : Real.exp (geometric i w) ≤
      (1 + highRead ρ R (radius (i+(w.1+w.2-2)))) /
        (1 + Real.exp (-(middle (i+w.1+1) (i+(w.1+w.2-2)) - radius (i+(w.1+w.2-2))) * R) *
          highRead ρ R (radius (i+(w.1+w.2-2))))) :
    GridProduct.Block.drop (highRead ρ R) i w = 0 := by
  rw [GridProduct.Block.drop_formula, max_eq_left]
  have hlow := high_logRatio_lower (i := i) cut long R
  have hp : 0 < (1 + highRead ρ R (radius (i+(w.1+w.2-2)))) /
      (1 + Real.exp (-(middle (i+w.1+1) (i+(w.1+w.2-2)) - radius (i+(w.1+w.2-2))) * R) *
        highRead ρ R (radius (i+(w.1+w.2-2)))) := by
    have hn : 0 ≤ highRead ρ R (radius (i+(w.1+w.2-2))) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    positivity
  have hlog : geometric i w ≤
      Real.log ((1 + highRead ρ R (radius (i+(w.1+w.2-2)))) /
        (1 + Real.exp (-(middle (i+w.1+1) (i+(w.1+w.2-2)) - radius (i+(w.1+w.2-2))) * R) *
          highRead ρ R (radius (i+(w.1+w.2-2))))) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) large
  linarith only [hlow, hlog]

end EnergyEntry
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
