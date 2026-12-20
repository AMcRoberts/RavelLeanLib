import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingMass


/-! # From finite Wilson placements to the complete physical series

Use a common mesh and volume for both signs. All constants are chosen
before the final horizon. No coefficient or nonzero spectrum is assumed
in the passage from the original two-point readings to the series.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}


open UV.Recut UV.Recut.SpectralBalance

namespace Waiting
variable {S : Row g slope m o hm F} {A : History.Family g slope} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows} {i : ℕ}

namespace Transport


/-- Use the original grid once per finite horizon. Both endpoint sums
are taken on that grid, before the limit. -/
theorem from_endpoints (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B : ℝ} (bound : ∀ K, ∃ᶠ a in nested, endCharge g slope (m a.2) (o a.1) i K ≤ B) :
    Summable (fun k => tick (i+k) * count C.law i k) ∧
    Summable (fun k => unpaired S.spectrum (i+k)) ∧
    Summable (fun k => excess S.spectrum (i+k)) ∧
    S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have paid := (all_endpoints hg hs C fit).mpr ⟨B,bound⟩
  obtain ⟨nz,full⟩ := (exact_cost C hs fit).mp paid
  have raw := ((physical_series C hs fit).mp paid).2
  refine ⟨?_,raw,full,nz,S.scale_of_excess hg hs nz fit full⟩
  obtain ⟨cap,hcap⟩ := paid
  refine summable_of_sum_range_le
    (fun k => mul_nonneg (tick_pos (i+k)).le
      (show 0 ≤ count C.law i k from Finset.sum_nonneg fun j _ =>
        (bounds C.law i j k).1))
    (show ∀ K, ∑ k ∈ Finset.range K, tick (i+k) * count C.law i k ≤ cap from ?_)
  intro K
  exact hcap (Set.mem_range_self K)

/-- The quantity to be estimated as a single signed sum over the
complete physical cuts. Only the two ends of each selected run remain. -/
theorem original_cuts (_hg : g.IsSimple) (_hs : 0 < slope)
    (_C : Record A W S row base rows) (_fit : radius i ≤ traceRadius)
    (K : ℕ) :
    ∀ᶠ a in nested,
      let N := m a.2
      let p := o a.1
      ∃ P Q : Finset ℕ, Disjoint P Q ∧ P.card = Q.card ∧
        (∀ j ∈ P ∪ Q, j ≤ K) ∧
        (∀ b, (P.filter (fun j => j ≤ b)).card ≤
          (Q.filter (fun j => j ≤ b)).card + 1) ∧
        endCharge g slope N p i K =
          (∑ j ∈ P, rawEnd g slope N p (i+j)) -
          ∑ j ∈ Q, rawEnd g slope N p (i+j) := by
  classical
  refine Eventually.of_forall fun a => ?_
  intro N p
  let X := UV.sample g slope m o a
  let T := selected X i K
  let U := T.image Nat.succ
  refine ⟨starts X i K, stops X i K,endpoints_disjoint _ _ _,
    endpoints_equal_card _ _ _,?_,?_,rfl⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with h|h
    · exact (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1).le
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp h).1
      exact Finset.mem_range.mp (Finset.mem_filter.mp hu).1
  · intro b
    let L := T.filter (fun j => j ≤ b)
    let R := U.filter (fun j => j ≤ b)
    have sub : L ⊆ insert b (T.filter (fun j => j < b)) := by
      intro j h
      obtain ⟨hj,jb⟩ := Finset.mem_filter.mp h
      rcases jb.eq_or_lt with e|e
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,e⟩))
    have shift : R = (T.filter (fun j => j < b)).image Nat.succ := by
      ext j
      constructor
      · intro h
        obtain ⟨mem,le⟩ := Finset.mem_filter.mp h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp mem
        exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,le⟩,rfl⟩
      · intro h
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨p,q⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,p,rfl⟩,q⟩
    have cmp : L.card ≤ R.card + 1 := by
      rw [shift,Finset.card_image_of_injective _ Nat.succ_injective]
      exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    have l : (starts X i K).filter (fun j => j ≤ b) = L \ R := by
      ext; simp only [L,R,U,T,starts,Finset.mem_sdiff,Finset.mem_filter]; tauto
    have r : (stops X i K).filter (fun j => j ≤ b) = R \ L := by
      ext; simp only [L,R,U,T,stops,Finset.mem_sdiff,Finset.mem_filter]; tauto
    rw [l,r]
    have hl := Finset.card_sdiff_add_card_inter L R
    have hr := Finset.card_sdiff_add_card_inter R L
    rw [Finset.inter_comm R L] at hr
    omega

/-- A negative drift at an occupied interval can only use the part of
the signed derivative which survives the common tilt. -/
theorem from_motion (_C : Record A W S row base rows) (_hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (nz : S.spectrum ≠ 0)
    (k : ℕ) : excess S.spectrum (i+k) ≤ shortfall S.spectrum (i+k) := by
  obtain ⟨cut,hn,_⟩ := S.pair.spectral
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  have pay := log_payment cut hn nz sm
  have pos := (reserve_bounds cut hn nz sm).1
  unfold signed at pay
  unfold excess shortfall
  exact max_le_max le_rfl (by linarith only [pay,pos])

theorem endpoint_estimate (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    {B : ℝ} (price : ∀ K,
      ∑ k ∈ Finset.range K, shortfall S.spectrum (i+k) ≤ B) :
    ∃ b, ∀ K, ∃ᶠ a in nested, endCharge g slope (m a.2) (o a.1) i K ≤ b := by
  have s := summable_of_sum_range_le
    (fun k => show 0 ≤ shortfall S.spectrum (i+k) from le_max_left _ _) price
  obtain ⟨_,_,_,pos,_⟩ := positive_of_shortfall hg hs S.pair.axial S.pair.spectral fit s
  have nz : S.spectrum ≠ 0 := by
    intro z
    rw [z,tilt,energyRead,integral_zero_measure,mul_zero,zero_mul] at pos
    exact lt_irrefl _ pos
  have paid : Summable (fun k => excess S.spectrum (i+k)) :=
    Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (from_motion C hs fit nz) s
  exact (all_endpoints hg hs C fit).mp ((exact_cost C hs fit).mpr ⟨nz,paid⟩)


/-- Price the actual width separately at each cut. The weight is the
drop of inverse logarithmic depth over that very interval. -/
def localRate (i a d : ℕ) :=
  width i a d * SpectralBalance.depth (i+a)^2

def localPrice (i : ℕ) (w : ℕ × ℕ) :=
  localRate i w.1 w.2 * ((SpectralBalance.depth (i+w.1))⁻¹ -
    (SpectralBalance.depth (i+(w.1+w.2)))⁻¹)

theorem compare_price (fit : radius i ≤ traceRadius) {a d : ℕ}
    (cap : d ≤ i+a+1) :
    width i a d ^ 2 ≤ 4 * localPrice i (a,d) ∧
    localPrice i (a,d) ≤ width i a d ^ 2 := by
  obtain ⟨wp,_,_,hi⟩ := width_clock cap
  have xp := zero_lt_one.trans_le (depth_one ((radius_anti (Nat.le_add_right i a)).trans fit))
  have le := depth_mono (show i+a ≤ i+(a+d) by omega)
  have yp := xp.trans_le le
  have nn : 0 ≤ localRate i a d := mul_nonneg wp (sq_nonneg _)
  constructor
  · rw [localPrice,← mul_assoc]
    exact log_collar fit cap nn le_rfl
  · change width i a d * SpectralBalance.depth (i+a)^2 *
      ((SpectralBalance.depth (i+a))⁻¹ - (SpectralBalance.depth (i+(a+d)))⁻¹)
      ≤ width i a d ^ 2
    have b := mul_le_mul_of_nonneg_left hi (mul_nonneg wp xp.le)
    have c := mul_le_mul_of_nonneg_left le (sq_nonneg (width i a d))
    field_simp
    linarith only [b,c]

def totalPrice (i : ℕ) (L : List (ℕ × ℕ)) := (L.map (localPrice i)).sum

theorem compare_list (fit : radius i ≤ traceRadius)
    (L : List (ℕ × ℕ)) (cap : ∀ w ∈ L, w.2 ≤ i+w.1+1) :
    bill i L ≤ 4 * totalPrice i L ∧ totalPrice i L ≤ bill i L := by
  induction L with
  | nil => simp [bill,totalPrice]
  | cons w L ih =>
    obtain ⟨l,r⟩ := ih (fun z hz => cap z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,q⟩ := compare_price fit (cap w List.mem_cons_self)
    change width i w.1 w.2 ^ 2 + bill i L ≤ 4 * (localPrice i w + totalPrice i L) ∧
      localPrice i w + totalPrice i L ≤ width i w.1 w.2 ^ 2 + bill i L
    exact ⟨by linarith only [l,p],add_le_add q r⟩

/-- The first-passage construction is used with no deletion of small
windows. In particular no uniform pointwise clock threshold is required. -/
theorem adaptive_price (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (K : ℕ) :
    ∃ L : List (ℕ × ℕ), Waiting.Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2) ∧
      costAt C.law i K ≤ radius i ^ 2 + 24 * totalPrice i L := by
  obtain ⟨L,mem,order,cost⟩ := disjoint_payment C fit (le_refl (0:ℝ)) K 0 (Nat.zero_le _)
  have c := (compare_list fit L (fun w h => (mem w h).2.2.1.2.1)).1
  refine ⟨L,order,fun w h => ⟨(mem w h).2.1,(mem w h).2.2.1⟩,?_⟩
  have initial : Waiting.potential C.law i 0 ≤ radius i ^ 2 := by
    have h := elementary C.law i 0
    simp only [Nat.cast_zero,zero_add] at h
    have nn : 0 ≤ count C.law i 0 :=
      Finset.sum_nonneg fun j _ => (bounds C.law i j 0).1
    simp only [Waiting.potential,Nat.add_zero]
    exact pow_le_pow_left₀ (mul_nonneg nn (radius_positive _).le)
      (mul_le_of_le_one_left (radius_positive _).le h) _
  have z : costAt C.law i 0 = 0 := by simp [costAt]
  rw [z,sub_zero,mul_zero,zero_mul,add_zero] at cost
  change costAt C.law i K ≤ Waiting.potential C.law i 0 + 6 * bill i L at cost
  linarith only [cost,c,initial]

theorem adaptive_iff (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    BddAbove (Set.range (costAt C.law i)) ↔
    ∃ B : ℝ, ∀ K : ℕ, ∀ L : List (ℕ × ℕ), Waiting.Ordered L →
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2) → totalPrice i L ≤ B := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨8*b,fun K L ord mem => ?_⟩
    have lo := (compare_list fit L (fun w hw => (mem w hw).2.2.1)).2
    exact (lo.trans (disjoint_lower C fit L ord mem)).trans
      (mul_le_mul_of_nonneg_left (h (Set.mem_range_self K)) (by norm_num))
  · rintro ⟨b,h⟩
    refine ⟨radius i ^ 2 + 24*b,?_⟩
    rintro _ ⟨K,rfl⟩
    obtain ⟨L,ord,mem,price⟩ := adaptive_price C fit K
    exact price.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h K L ord mem) (by norm_num)))

/-- The clock is local. Only the integrated debit over disjoint windows
must be bounded as the horizon grows. This is exact in both directions. -/
theorem adaptive_complete (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius) :
    (∃ B : ℝ, ∀ K : ℕ, ∀ L : List (ℕ × ℕ), Waiting.Ordered L →
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2) → totalPrice i L ≤ B) ↔
    Summable (fun k => tick (i+k) * count C.law i k) ∧
    Summable (fun k => unpaired S.spectrum (i+k)) ∧
    Summable (fun k => excess S.spectrum (i+k)) ∧
    S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  rw [← adaptive_iff C fit]
  constructor
  · intro paid
    obtain ⟨b,bound⟩ := (all_endpoints hg hs C fit).mp paid
    exact from_endpoints hg hs C fit bound
  · rintro ⟨h,_⟩
    refine ⟨∑' k, tick (i+k) * count C.law i k,?_⟩
    rintro _ ⟨K,rfl⟩
    exact h.sum_le_tsum (Finset.range K) (fun k _ =>
      mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1))

/-- One rate per measured window. Their weights telescope even when
the rates are unbounded and no fixed match depth is available. -/
theorem clock_weights (fit : radius i ≤ traceRadius)
    (L : List (ℕ × ℕ)) (order : Waiting.Ordered L) {K : ℕ}
    (inside : ∀ w ∈ L, w.1+w.2 ≤ K) :
    (L.map (fun w => (SpectralBalance.depth (i+w.1))⁻¹ -
      (SpectralBalance.depth (i+(w.1+w.2)))⁻¹)).sum ≤
        (SpectralBalance.depth i)⁻¹ - (SpectralBalance.depth (i+K))⁻¹ := by
  let P := fun j => (SpectralBalance.depth (i+j))⁻¹
  have mono : Antitone P := by
    intro j k le
    have jp := zero_lt_one.trans_le (depth_one ((radius_anti (Nat.le_add_right i j)).trans fit))
    exact inv_anti₀ jp (depth_mono (Nat.add_le_add_left le i))
  suffices ∀ a ≤ K, (∀ w ∈ L, a ≤ w.1) →
      (L.map (fun w => P w.1 - P (w.1+w.2))).sum ≤ P a - P K from
    this 0 (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
  induction L with
  | nil =>
    intro a le _
    simpa using sub_nonneg.mpr (mono le)
  | cons w L ih =>
    intro a le low
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    have first := mono (low w List.mem_cons_self)
    have tail := ih rest (fun z hz => inside z (List.mem_cons_of_mem w hz))
      (w.1+w.2) (inside w List.mem_cons_self) before
    rw [List.map_cons,List.sum_cons]
    linarith only [first,tail]

end Transport
end Waiting
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
