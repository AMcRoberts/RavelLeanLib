import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonSeed
/-! # Pisot first-entry widths on the ordered Wilson grids -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
open WilsonTicks Passage
noncomputable section
open scoped Classical

variable {P : Target} {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {X : ℕ → ℝ → ℝ} {S : Row g slope m o hm X} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

namespace Forest
variable (F : Forest P) (b : Fin F.roots)

/-- Fraction of the return overlap first entering coincidence between
observations d and d+1. The first observation is depth zero. -/
def released (clock : Clock) (d : ℕ) : ℝ :=
  (F.liveWidth b (clock.depth d) - F.liveWidth b (clock.depth (d+1))) /
    ovLen P.ell (F.seed b)

theorem live_nn (d : ℕ) : 0 ≤ F.liveWidth b d := by
  have e := F.nested_width b d d le_rfl
  rw [Nat.sub_self,pow_zero,one_mul] at e
  unfold liveWidth
  rw [← e]
  apply div_nonneg _ (pow_pos (zero_lt_one.trans P.pisot.2.1) d).le
  exact Finset.sum_nonneg fun j _ => ite_nonneg le_rfl (F.positive d b j).le

theorem released_nn (clock : Clock) (d : ℕ) : 0 ≤ F.released b clock d := by
  let a := clock.depth d
  let c := clock.depth (d+1)
  have ac : a ≤ c := clock.ordered (Nat.le_succ _)
  have pos := zero_lt_one.trans P.pisot.2.1
  have cmp : unmatchedWidth P.sigma P.beta P.ell c (F.seed b) ≤
      P.beta^(c-a) * unmatchedWidth P.sigma P.beta P.ell a (F.seed b) := by
    rw [← F.nested_width b a c ac]
    have e := F.nested_width b c c le_rfl
    rw [Nat.sub_self,pow_zero,one_mul] at e
    rw [← e]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : F.marked c b j a
    · rw [if_pos (F.marked_later _ _ _ ac le_rfl h),if_pos h]
    rw [if_neg h]
    split
    · exact (F.positive _ _ _).le
    · exact le_rfl
  apply div_nonneg (sub_nonneg.mpr ?_) (F.root_pos b).le
  apply (div_le_div_iff₀ (pow_pos pos c) (pow_pos pos a)).mpr
  apply (mul_le_mul_of_nonneg_right cmp (pow_pos pos a).le).trans_eq
  calc
    _ = unmatchedWidth P.sigma P.beta P.ell a (F.seed b) *
          (P.beta^(c-a) * P.beta^a) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel ac]

/-- Determine the first block by the actual contraction on the seed. -/
theorem first_block (nc : ¬ coincident (F.seed b)) :
    ∃ clock : Clock, StrictMono clock.depth ∧ traceRadius ≤ F.released b clock 0 := by
  obtain ⟨L,q,lp,qn,lt,decay⟩ := unmatched_decay P.pisot P.irreducible P.nonsingular P.lengths
  obtain ⟨j,jp,small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one qn lt).eventually
      (gt_mem_nhds (sub_pos.mpr radius_lt)))).exists
  have strict : StrictMono (fun r : ℕ => r*(j*L)) :=
    fun _ _ h => Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos jp lp)
  let clock : Clock := ⟨fun r => r*(j*L),Nat.zero_mul _,strict.monotone,strict.tendsto_atTop⟩
  refine ⟨clock,strict,?_⟩
  have w : F.liveWidth b (j*L) ≤ q^j * ovLen P.ell (F.seed b) := by
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans P.pisot.2.1) (j*L))).mpr
    exact (decay _ (F.realized b) j).trans_eq (by ring)
  have start : F.liveWidth b 0 = ovLen P.ell (F.seed b) := by
    simp [liveWidth,unmatchedWidth,wordIter,unmatchedWeight,nc]
  apply (le_div_iff₀ (F.root_pos b)).mpr
  rw [clock.initial,start,show clock.depth (0+1) = j*L from Nat.one_mul _]
  linarith only [w,mul_lt_mul_of_pos_right small (F.root_pos b)]

theorem allocate (clock : Clock) (G : Grid) (wide : G.horizon ≤ G.denominator)
    (fit : radius G.start ≤ traceRadius)
    (paid : ∀ d < G.horizon, G.layer G.horizon d ≤ G.denominator * F.released b clock d) :
    Feasible P clock G := by
  apply (feasible_iff_rank_test P clock G fit).mpr
  refine ⟨F,F.directScale b G,F.direct_nn b G,(renewal_test _ _ _ _ wide).mpr
    ⟨F.direct_total b G,?_,?_⟩⟩
  · rintro ⟨_ | d,lt⟩
    · change (G.exactDemand 0:ℝ) + (if 0 < G.horizon then _ else _) ≤ _
      rw [F.direct_prior,F.direct_prior]
      simp only [beforeRank,if_true,div_self (F.root_pos b).ne',mul_one]
      split
      · rename_i pos
        rw [G.exact_zero pos,Nat.cast_zero,zero_add]
        have z : F.liveWidth b 0 ≤ ovLen P.ell (F.seed b) := by
          by_cases h : coincident (F.seed b)
          · simpa [liveWidth,unmatchedWidth,wordIter,unmatchedWeight,h] using (F.root_pos b).le
          · simp [liveWidth,unmatchedWidth,wordIter,unmatchedWeight,h]
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,clock.initial]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (F.root_pos b)).mpr z)
      · rw [add_zero]
        exact_mod_cast (G.exact_le_tail 0).trans (G.tail_le _)
    · have dh : d < G.horizon := by omega
      have bound := paid d dh
      rw [G.rank_tail dh] at bound
      have cmp := (Nat.cast_le (α := ℝ)).mpr (G.exact_le_tail ⟨d+1,lt⟩)
      rw [F.direct_prior,F.direct_prior]
      simp only [beforeRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      unfold released at bound
      rw [sub_div,mul_sub] at bound
      split
      · exact le_sub_iff_add_le.mp (cmp.trans bound)
      · rw [add_zero]
        exact (cmp.trans bound).trans (sub_le_self _ (mul_nonneg (by positivity)
          (div_nonneg (F.live_nn b _) (F.root_pos b).le)))
  · rintro ⟨_ | d,lt⟩
    · rw [F.direct_prior]
      simp [beforeRank,(F.root_pos b).ne',show (⟨0,lt⟩ : Fin (G.horizon+1)) = 0 from rfl,G.tail_zero]
    · have dh : d < G.horizon := by omega
      have bound := paid d dh
      rw [G.rank_tail dh] at bound
      rw [F.direct_prior]
      simp only [beforeRank,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact bound.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_self _ (F.live_nn b _)) (F.root_pos b).le)
        (by positivity))

end Forest

/-- Discard the paid cuts before measuring the remaining interval.
The lower endpoint supplies the rounding slack at every fixed horizon. -/
theorem layer_cover (hm : StrictMono m) (fit : radius i ≤ traceRadius)
    (K d : ℕ) {u : ℝ} (nn : 0 ≤ u)
    (early : ∀ k < K, d ≤ k → u < radius (i+k) →
      ∀ᶠ a in nested, Hit g slope m o i a (k-d) k) :
    ∀ᶠ a in nested, let G : Grid := ⟨g,slope,m,o,i,a,K⟩
      G.layer K d ≤ G.denominator * u := by
  have each (k : ℕ) (hk : k < K) : ∀ᶠ a in nested,
      Hit g slope m o i a (k-d) k ∨ k < d ∨
      (addr (m a.2) i k : ℝ) - addr (m a.2) i K ≤ ((m a.2:ℝ)+2) * u := by
    by_cases low : k < d
    · exact Eventually.of_forall fun _ => Or.inr (Or.inl low)
    rcases lt_or_ge u (radius (i+k)) with small|big
    · exact (early k hk (le_of_not_gt low) small).mono
        fun _ h => Or.inl h
    have lim := (address_limit (i := i) hm k).sub (address_limit (i := i) hm K)
    filter_upwards [lim.eventually (gt_mem_nhds
      ((sub_lt_self _ (radius_positive (i+K))).trans_le big))] with a ha
    right; right
    rw [← sub_div] at ha
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < (m a.2:ℝ)+2)).mp ha.le
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr
    (fun k h => each k (Finset.mem_range.mp h))] with a cuts
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  let T := Finset.univ.filter (fun t : G.Tick => d < G.copies K t)
  let v := addr (m a.2) i
  have dp : (0:ℝ) ≤ G.denominator := by positivity
  change G.layer K d ≤ G.denominator * u
  unfold Grid.layer
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (T.card:ℝ) ≤ _
  rcases T.eq_empty_or_nonempty with e|h
  · rw [e,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg dp nn
  let t := T.max' h
  obtain ⟨k,hk,band,dk⟩ := Grid.locate (Finset.mem_filter.mp (T.max'_mem h)).2
  let s : G.State := ⟨t,k,d,band,hk,dk⟩
  have no : ¬ Hit g slope m o i a (k-d) k :=
    (Grid.rank_live (G := G) fit s hk).mp (Finset.mem_filter.mp (T.max'_mem h)).2
  have bound := ((cuts k (Finset.mem_range.mpr hk)).resolve_left no).resolve_left dk.not_gt
  have sub : T.image Fin.val ⊆ Finset.Ico (v K) (v k) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨l,hl,bx,_⟩ := Grid.locate (Finset.mem_filter.mp hx).2
    exact Finset.mem_Ico.mpr ⟨(addr_anti _ _ (show l+1 ≤ K from hl)).trans bx.1,
      lt_of_le_of_lt (show x.val ≤ t.val from T.le_max' x hx) band.2⟩
  have size := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at size
  apply (Nat.cast_le (α := ℝ)).mpr size |>.trans
  rw [Nat.cast_sub (addr_anti _ _ hk.le)]
  simpa [G,Grid.denominator,v] using bound

theorem grid_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (F : Forest P) (b : Fin F.roots) (clock : Clock)
    (strict : StrictMono clock.depth) (initial : traceRadius ≤ F.released b clock 0)
    (cross : ∀ d > 0, ∀ k ≥ d, F.released b clock d < radius (i+k) →
      ∀ᶠ a in nested, Hit g slope m o i a (k-d) k) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have grids : ∀ K : ℕ, ∀ᶠ a in nested, Feasible P clock ⟨g,slope,m,o,i,a,K⟩ := by
    intro K
    have pay (d : ℕ) := layer_cover (g := g) (slope := slope) (o := o) hm fit K d (F.released_nn b clock d) (by
      intro k _ dk small
      rcases d with _|d
      · exact False.elim (small.not_ge
          ((radius_anti (Nat.le_add_right i k)).trans (fit.trans initial)))
      exact cross _ (Nat.succ_pos d) k dk small)
    filter_upwards [(hm.tendsto_atTop.comp nested_mesh).eventually (eventually_ge_atTop K),
      (eventually_all_finset (Finset.range K)).mpr (fun d _ => pay d)] with a big all
    exact F.allocate b clock _ (big.trans (Nat.le_add_right _ _)) fit
      (fun d h => all d (Finset.mem_range.mpr h))
  let c := ofFeasible P clock fit grids
  have done := series hg hs C c (clock.pays_of_strict strict)
  exact ⟨(one_passage_iff hg hs C c).mpr done,done⟩

namespace Forest
variable (F : Forest P) (b : Fin F.roots) (clock : Clock)

/-- The released widths telescope even on a clock with repeated depths. -/
theorem finite_release (K : ℕ) :
    (∑ d ∈ Finset.range K, F.released b clock d) =
      (F.liveWidth b 0 - F.liveWidth b (clock.depth K)) / ovLen P.ell (F.seed b) := by
  simp only [released,← Finset.sum_div]
  rw [Finset.sum_range_sub' (fun d => F.liveWidth b (clock.depth d)),clock.initial]

theorem release_series : Summable (F.released b clock) := by
  refine summable_of_sum_range_le (F.released_nn b clock)
    (c := F.liveWidth b 0 / ovLen P.ell (F.seed b)) ?_
  intro K
  rw [F.finite_release]
  exact div_le_div_of_nonneg_right (sub_le_self _ (F.live_nn b _)) (F.root_pos b).le

/-- The first depleted diagonal is finite before any Wilson grid is read. -/
theorem depleted (i : ℕ) : ∃ d, F.released b clock d < radius (i+d) := by
  by_contra! h
  have sums := Summable.of_nonneg_of_le (fun d => (radius_positive (i+d)).le)
    h (F.release_series b clock)
  have eq : (fun d => radius (i+d)) = fun d : ℕ => ((↑(d+(i+1):ℕ):ℝ))⁻¹ := by
    funext d
    unfold radius
    push_cast
    ring_nf
  rw [eq] at sums
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)⁻¹) (i+1)).mp sums)

def firstCut (i : ℕ) := Nat.find (F.depleted b clock i)

/-- At cut k read just the youngest mark needing a payment. -/
def rankAt (i k : ℕ) :=
  Nat.find (show ∃ d : ℕ, k < d ∨ F.released b clock d < radius (i+k) from
    ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩)

theorem first_rank (i : ℕ) :
    F.rankAt b clock i (F.firstCut b clock i) = F.firstCut b clock i := by
  let k := F.firstCut b clock i
  let ex : ∃ d : ℕ, k < d ∨ F.released b clock d < radius (i+k) :=
    ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩
  change Nat.find ex = k
  apply le_antisymm (Nat.find_min' ex (Or.inr (Nat.find_spec (F.depleted b clock i))))
  by_contra! lt
  have low := (Nat.find_spec ex).resolve_left lt.not_gt
  exact Nat.find_min (F.depleted b clock i) lt
    (low.trans_le (radius_anti (Nat.add_le_add_left lt.le i)))

/-- Every test concerns actual original odd addresses on the same grid.
At ranks with enough geometric width there is no test. -/
def reads (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) :=
  ∀ k, F.rankAt b clock i k ≤ k →
    ∀ᶠ a in nested, Hit g slope m o i a (k-F.rankAt b clock i k) k

theorem first_passage (readout : F.reads b clock g slope m o i) :
    ∀ᶠ a in nested, Hit g slope m o i a 0 (F.firstCut b clock i) := by
  have atCut := readout _ (F.first_rank b clock i).le
  rwa [F.first_rank,Nat.sub_self] at atCut

theorem carry (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (strict : StrictMono clock.depth) (initial : traceRadius ≤ F.released b clock 0)
    (readout : F.reads b clock g slope m o i) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  apply grid_transfer hg hs C fit F b clock strict initial
  intro d _ k dk small
  have le : F.rankAt b clock i k ≤ d := Nat.find_min' _ (Or.inr small)
  exact (readout k (le.trans dk)).mono fun _ hit =>
    native_prefix fit (Nat.sub_le_sub_left le _) hit

end Forest

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
