import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonFirstEntry

/-! # The signed first-entry sum on the original Wilson sweep

All cohorts and all selected windows may compensate one another.
The loss at the omitted Pisot depths is charged only once per start.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
namespace GridProduct.Block
variable {g : GaugeGroup} {slope : ℝ} {i : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target} (B : Block P) (F : Forest P) (b : Fin F.roots)

def matched (g : GaugeGroup) (slope : ℝ) (N p i : ℕ) (L : List (ℕ × ℕ)) :=
  (L.map fun w => ∑ d ∈ Finset.range (B.stopAt i w), B.firstCharge F b g slope N p i w d).sum

theorem budget (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (L : List (ℕ × ℕ)) (ord : Ordered L) (long : ∀ w ∈ L, 8 ≤ w.2) :
    ∀ᶠ a in nested, net g slope (m a.2) (o a.1) i L ≤
      B.matched F b g slope (m a.2) (o a.1) i L +
        ∑ j ∈ (L.map Prod.fst).toFinset, tick (i+j) := by
  induction L with
  | nil => simp [net,matched]
  | cons w L ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp ord
    have len := long w List.mem_cons_self
    have distinct : w.1 ∉ (L.map Prod.fst).toFinset := by
      intro h
      obtain ⟨z,hz,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have := before z hz
      omega
    filter_upwards [ih rest (fun z hz => long z (List.mem_cons_of_mem _ hz)),
      B.net_upper F b hs C fit nc w len,strip_value hs C fit w len] with a tail first eq
    rw [eq] at first
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert distinct]
    change geometric i w - (∑ q ∈ cells (m a.2) i w, hazard g slope (m a.2) (o a.1) q) +
      net g slope (m a.2) (o a.1) i L ≤
      ((∑ d ∈ Finset.range (B.stopAt i w), B.firstCharge F b g slope (m a.2) (o a.1) i w d)
        + B.matched F b g slope (m a.2) (o a.1) i L) + _
    linarith only [first,tail]

theorem signed_bound (hs : 0 < slope) (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (nc : ¬ coincident (F.seed b))
    (L : List (ℕ × ℕ)) (ord : Ordered L) (long : ∀ w ∈ L, 8 ≤ w.2) :
    ∀ᶠ a in nested, net g slope (m a.2) (o a.1) i L ≤
      B.matched F b g slope (m a.2) (o a.1) i L + radius i := by
  filter_upwards [B.budget F b hs C fit nc L ord long] with a e
  apply e.trans
  apply add_le_add le_rfl
  let s := (L.map Prod.fst).toFinset
  let K := s.sup id + 1
  have sub : s ⊆ Finset.range K :=
    fun j h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) h))
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (tick_pos (i+j)).le)).trans
  have telesc : ∑ j ∈ Finset.range K, tick (i+j) = radius i - radius (i+K) := by
    simpa [tick,Nat.add_assoc] using Finset.sum_range_sub' (fun k => radius (i+k)) K
  rw [telesc]
  exact sub_le_self _ (radius_positive _).le

/-- No positive fixed reading, spectral lower bound or pricing hypothesis
is used. For each horizon the disjoint list precedes the ordered filter. -/
theorem horizon (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) :
    ∃ H : ℝ, ∀ K : ℕ, ∃ L : List (ℕ × ℕ), Ordered L ∧
      (∀ w ∈ L, w.1+w.2 ≤ K ∧ window C.law i w.1 w.2 ∧ 8 ≤ w.2) ∧
      costAt C.law i K ≤ H + 6 * bill i L ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a in nested,
        43/192 * bill i L ≤ B.matched F b g slope (m a.2) (o a.1) i L + radius i + ε := by
  obtain ⟨H,fam⟩ := unconditional_selection hs C fit
  refine ⟨H,fun K => ?_⟩
  obtain ⟨L,ord,ok,price,cost⟩ := fam K
  refine ⟨L,ord,ok,cost,fun ε ep => ?_⟩
  have long (w) (h : w ∈ L) := (ok w h).2.2
  have lower := (Real.exp_lt_exp.mpr
    (show 3/16*bill i L-2*ε < 3/16*bill i L by linarith)).trans_le price
  filter_upwards [B.signed_bound F b hs C fit nc L ord long,pay_all hg hs C fit L long,
    (augmented_limit hg hs C fit L).eventually (lt_mem_nhds lower)] with a bound half large
  have sq := pow_le_pow_left₀ (abs_nonneg _) half 2
  rw [sq_abs,← Real.exp_nat_mul] at sq
  have e := (large.trans_le (product_refund _ fit L
    (fun w h => ⟨long w h,(ok w h).2.1.2.1⟩))).trans_le
      (mul_le_mul_of_nonneg_left sq (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_lt_exp] at e
  push_cast at e
  linarith only [bound,e]

theorem signed_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {D c : ℝ} (rate : c < 43/192)
    (cap : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, B.matched F b g slope (m a.2) (o a.1) i L ≤ D + c * bill i L) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) := by
  obtain ⟨H,each⟩ := B.horizon F b hg hs C fit nc
  have paid : BddAbove (range (costAt C.law i)) := by
    refine ⟨H + 6*((D+radius i+1)/(43/192-c)),?_⟩
    rintro _ ⟨K,rfl⟩
    obtain ⟨L,ord,ok,cost,h⟩ := each K
    obtain ⟨_,hi,lo⟩ := ((cap L ord (fun w hw => (ok w hw).2)).and_eventually (h 1 one_pos)).exists
    apply cost.trans
    gcongr
    apply (le_div_iff₀ (sub_pos.mpr rate)).mpr
    linarith only [lo,hi]
  have out := (Transport.adaptive_complete hg hs C fit).mp ((Transport.adaptive_iff C fit).mp paid)
  exact ⟨(anchor_iff hg hs S.pair.axial S.pair.spectral).mpr out.2.2.2.1,out⟩

end GridProduct.Block

namespace GridProduct
variable {g : GaugeGroup} {slope : ℝ} {i : ℕ}
  {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {P : Target} (F : Forest P) (b : Fin F.roots)

/-- The original substitution supplies the contraction. The remaining
estimate concerns the signed first entries on the two Wilson planes. -/
theorem pisot_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (nc : ¬ coincident (F.seed b)) {D c : ℝ} (rate : c < 43/192)
    (cap : ∀ L : List (ℕ × ℕ), Ordered L →
      (∀ w ∈ L, window C.law i w.1 w.2 ∧ 8 ≤ w.2) →
      ∃ᶠ a in nested, (block P).matched F b g slope (m a.2) (o a.1) i L ≤ D + c * bill i L) :
    anchored g slope m o ∧ Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ x, S.Calibrated x) :=
  (block P).signed_transfer F b hg hs C fit nc rate cap

end GridProduct
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
