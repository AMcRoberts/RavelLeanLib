import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonGridProduct

/-! # Conditioning the whole projection product with the vacuum

The auxiliary constant channel has the same unscaled weight as the
envelope. This avoids dividing by a potentially disappearing clover
correlation. The waiting count and its visibility rule remain unchanged.
-/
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

def augmented (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (t : ℝ) :=
  envelope g slope N p + grid g slope N p t

def plusOne (R : ℝ → ℝ) (t : ℝ) := 1 + R t

theorem normalize {N p : ℕ} (pos : 0 < envelope g slope N p)
    (L : List (ℕ × ℕ)) :
    product (augmented g slope N p) i L =
      product (plusOne (atTime g slope N p)) i L := by
  have eq : plusOne (atTime g slope N p) =
      fun t => scale g slope N p ^ 2 * augmented g slope N p t := by
    funext t
    have e : scale g slope N p ^ 2 * envelope g slope N p = 1 := by
      rw [scale,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
    rw [augmented,mul_add,e]
    rfl
  rw [eq,scale_cancel _ (pow_pos (show 0 < scale g slope N p by
    unfold scale; positivity) 2)]

theorem augmented_limit (hg : g.IsSimple) (hs : 0 < slope)
    (_C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (L : List (ℕ × ℕ)) :
    Tendsto (fun a : ℕ × ℕ => product (augmented g slope (m a.2) (o a.1)) i L)
      nested (𝓝 (product (plusOne S.timeRead) i L)) := by
  have one (j n : ℕ) (ij : i ≤ j) (ine : i ≤ n) :
      Tendsto (fun a => factor (plusOne (UV.sample g slope m o a)) j n) nested
        (𝓝 (factor (plusOne S.timeRead) j n)) := by
    have p := (radius_anti ij).trans fit
    have q := (radius_anti ine).trans fit
    have sm : radius j/2 + radius n/2 < 1 := by linarith only [p,q,radius_lt]
    have u := (UV.fixed S.pair.axial
      (add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n))) sm).const_add 1
    have v := (UV.fixed S.pair.axial (radius_positive n) (q.trans_lt radius_lt)).const_add 1
    have nn := (limit_order S.pair.axial hs (radius_positive n) le_rfl).1
    exact ((u.pow 2).const_mul _).div ((v.pow 2).const_mul _)
      (mul_pos (zoomWeight_pos (radius_positive n) (q.trans_lt radius_lt))
        (pow_pos (by linarith : 0 < 1 + S.timeRead (radius n)) 2)).ne'
  have lim : Tendsto (fun a => product (plusOne (UV.sample g slope m o a)) i L)
      nested (𝓝 (product (plusOne S.timeRead) i L)) := by
    induction L with
    | nil => simp [product]
    | cons w L ih =>
      exact (one _ _ (show i ≤ i+w.1+1 by omega)
        (show i ≤ i+(w.1+w.2-2) by omega)).mul ih
  obtain ⟨_,_,env⟩ := scale_bounds hg hs
  apply lim.congr'
  filter_upwards [(hm.tendsto_atTop.comp nested_mesh).eventually env] with a h
  exact (normalize (h (o a.1)).2.1 L).symm

theorem factor_mono {R : ℝ → ℝ} (small : radius j ≤ traceRadius)
    (le : j ≤ n) (a : 0 < R (radius j/2 + radius n/2))
    (ord : R (radius j/2 + radius n/2) ≤ R (radius n)) :
    factor R j n ≤ factor (plusOne R) j n := by
  have p := zoomWeight_pos (radius_positive j) (small.trans_lt radius_lt)
  have q := zoomWeight_pos (radius_positive n)
    ((radius_anti le).trans_lt (small.trans_lt radius_lt))
  have b := a.trans_le ord
  have cmp : R (radius j/2+radius n/2) / R (radius n) ≤
      (1+R (radius j/2+radius n/2))/(1+R (radius n)) := by
    rw [div_le_div_iff₀ b (by positivity)]
    linarith only [ord]
  unfold factor plusOne
  rw [mul_div_mul_comm,mul_div_mul_comm (zoomWeight _) ((1+_)^2),← div_pow,← div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos a b).le cmp 2) (div_pos p q).le

theorem covers (hs : 0 < slope) (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0) (L : List (ℕ × ℕ))
    (long : ∀ w ∈ L, 8 ≤ w.2) :
    Real.exp (projectionSum S.spectrum i L) ≤ product (plusOne S.timeRead) i L := by
  obtain ⟨cut,_,_,_,law,_⟩ := S.pair.spectral
  induction L with
  | nil => simp [projectionSum,product]
  | cons w L ih =>
    have len := long w List.mem_cons_self
    have step (j n : ℕ) (ij : i ≤ j) (le : j ≤ n) :
        Real.exp (projected S.spectrum j n) ≤ factor (plusOne S.timeRead) j n := by
      have sm := (radius_anti ij).trans fit
      have mp := add_pos (half_pos (radius_positive j)) (half_pos (radius_positive n))
      have a : 0 < S.timeRead (radius j/2 + radius n/2) := by
        rw [law _ mp]; exact read_pos cut nz mp
      have ord := (limit_order S.pair.axial hs (radius_positive n)
        (show radius n ≤ radius j/2+radius n/2 by linarith [radius_anti le])).2
      apply le_trans _ (factor_mono sm le a ord)
      rw [← factor_eq cut nz sm ((radius_anti le).trans sm)]
      simp only [factor,law _ mp,law _ (radius_positive n),le_refl]
    simp only [projectionSum,List.map_cons,List.sum_cons,Real.exp_add]
    exact mul_le_mul (step _ _ (show i ≤ i+w.1+1 by omega)
      (show i+w.1+1 ≤ i+(w.1+w.2-2) by omega))
      (ih (fun z hz => long z (List.mem_cons_of_mem _ hz))) (Real.exp_pos _).le
      ((Real.exp_pos _).le.trans (step _ _ (show i ≤ i+w.1+1 by omega)
        (show i+w.1+1 ≤ i+(w.1+w.2-2) by omega)))

/-- Even a vanishing limiting trace retains the full dimension factor.
The log of this factor pays the window directly. -/
theorem flat_bill (fit : radius i ≤ traceRadius) (L : List (ℕ × ℕ))
    (ok : ∀ w ∈ L, 8 ≤ w.2 ∧ w.2 ≤ i+w.1+1) :
    Real.exp (3/16 * bill i L) ≤ product (fun _ => 1) i L := by
  induction L with
  | nil => simp [bill,product]
  | cons w L ih =>
    obtain ⟨long,cap⟩ := ok w List.mem_cons_self
    let j := i+w.1+1
    let n := i+(w.1+w.2-2)
    have le : j ≤ n := by unfold j n; omega
    have sm := (radius_anti (show i ≤ j by unfold j; omega)).trans fit
    have wp := zoomWeight_pos (radius_positive _) (sm.trans_lt radius_lt)
    have wq := zoomWeight_pos (radius_positive n) ((radius_anti le).trans_lt (sm.trans_lt radius_lt))
    have h : 3/16 * width i w.1 w.2 ^ 2 ≤ windowRoom j n := by
      have lower := room_lower sm le
      have u := width_price long cap
      dsimp only [j,n] at lower ⊢
      dsimp only at u
      linarith only [lower,u]
    have step : Real.exp (3/16 * width i w.1 w.2 ^ 2) ≤ factor (fun _ => 1) j n := by
      simp only [factor,one_pow,mul_one]
      apply (Real.log_le_log_iff (Real.exp_pos _) (div_pos wp wq)).mp
      rw [Real.log_exp,Real.log_div wp.ne' wq.ne']
      exact h.trans (sub_le_self _ (mul_nonneg (threshold_positive sm).le
        (sub_nonneg.mpr (radius_anti le))))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem _ hz))
    change Real.exp (3/16 * (width i w.1 w.2 ^ 2 + bill i L)) ≤
      factor (fun _ => 1) j n * product (fun _ => 1) i L
    rw [mul_add,Real.exp_add]
    exact mul_le_mul step rest (Real.exp_pos _).le ((Real.exp_pos _).le.trans step)

theorem unconditional_selection (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    ∃ H : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      Real.exp (3/16 * bill i L) ≤ product (plusOne S.timeRead) i L ∧
      costAt C.law i K ≤ H + 6 * bill i L := by
  by_cases nz : S.spectrum ≠ 0
  · obtain ⟨H,fam⟩ := selected_family C hs fit nz
    refine ⟨H,fun K => ?_⟩
    obtain ⟨L,ord,ok,price,cost⟩ := fam K
    exact ⟨L,ord,ok,(Real.exp_le_exp.mpr (by linarith only [price] :
      3/16 * bill i L ≤ projectionSum S.spectrum i L)).trans
      (covers hs C fit nz L (fun w h => (ok w h).2.2)),cost⟩
  obtain ⟨_,_,_,_,law,_⟩ := S.pair.spectral
  have flat (t : ℝ) (tp : 0 < t) : plusOne S.timeRead t = 1 := by
    rw [plusOne,law t tp,not_ne_iff.mp nz]
    simp [energyRead]
  have same (L : List (ℕ × ℕ)) : product (plusOne S.timeRead) i L = product (fun _ => 1) i L := by
    have eq (j n : ℕ) : factor (plusOne S.timeRead) j n = factor (fun _ => 1) j n := by
      rw [factor,factor,flat _ (add_pos (half_pos (radius_positive _)) (half_pos (radius_positive _))),
        flat _ (radius_positive _)]
    simp only [product,eq]
  refine ⟨Waiting.potential C.law i 0 + 24*8*Real.sqrt (radius i),fun K => ?_⟩
  obtain ⟨L,mem,ord,cost⟩ := disjoint_payment C fit (by norm_num : (0:ℝ) ≤ 8) K 0 (Nat.zero_le _)
  have len (w) (hw : w ∈ L) : 8 ≤ w.2 := by
    have one : 1 ≤ Real.sqrt ((↑(i+w.1:ℕ):ℝ)+1) :=
      Real.one_le_sqrt.mpr (by simp; positivity)
    have e := (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 8) one).trans (mem w hw).2.2.2.le
    exact_mod_cast e
  refine ⟨L,ord,fun w h => ⟨(mem w h).2.1,(mem w h).2.2.1,len w h⟩,?_,?_⟩
  · rw [same]
    exact flat_bill fit L (fun w h => ⟨len w h,(mem w h).2.2.1.2.1⟩)
  have z : costAt C.law i 0 = 0 := by simp [costAt]
  rw [z,sub_zero,Nat.add_zero] at cost
  change costAt C.law i K ≤ Waiting.potential C.law i 0 +
    24*8*(Real.sqrt (radius i) - Real.sqrt (radius (i+K))) + 6 * bill i L at cost
  linarith only [cost,Real.sqrt_nonneg (radius (i+K))]

theorem forced_augmented (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {c : ℝ} (rate : c < 3/16)
    (unfunded : ¬ BddAbove (Set.range (costAt C.law i))) (B : ℝ) :
    ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      ∀ᶠ a in nested, Real.exp (B + c * bill i L) <
        product (augmented g slope (m a.2) (o a.1)) i L := by
  obtain ⟨H,fam⟩ := unconditional_selection hs C fit
  obtain ⟨K,high⟩ : ∃ K, H + 6*(B/(3/16-c)) < costAt C.law i K := by
    by_contra! no
    exact unfunded ⟨_,by rintro _ ⟨k,rfl⟩; exact no k⟩
  obtain ⟨L,ord,ok,price,cost⟩ := fam K
  have lt : B/(3/16-c) < bill i L := by linarith only [cost,high]
  have cmp : B+c*bill i L < 3/16*bill i L := by
    linarith only [(div_lt_iff₀ (sub_pos.mpr rate)).mp lt]
  exact ⟨L,ord,fun w h => (ok w h).2,(augmented_limit hg hs C fit L).eventually
    (lt_mem_nhds ((Real.exp_lt_exp.mpr cmp).trans_le price))⟩

theorem augmented_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B c : ℝ} (rate : c < 3/16)
    (bound : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, product (augmented g slope (m a.2) (o a.1)) i L ≤
        Real.exp (B + c * bill i L)) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  have paid : BddAbove (Set.range (costAt C.law i)) := by
    by_contra miss
    obtain ⟨L,ord,ok,large⟩ := forced_augmented hg hs C fit rate miss B
    obtain ⟨_,low,high⟩ := ((bound L ord ok).and_eventually large).exists
    exact low.not_gt high
  have out := (Transport.adaptive_complete hg hs C fit).mp ((Transport.adaptive_iff C fit).mp paid)
  exact ⟨(anchor_iff hg hs S.pair.axial S.pair.spectral).mpr out.2.2.2.1,out⟩

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
