import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonRanks

/-! # Native demand and the first payment

If the first mark is still unpaid at a fixed finite horizon, every
younger mark is unpaid at each preceding cut. The tail demand is
then the entire interval between two original odd addresses. Its
normalized length has an exact limit. One strict improvement on that
value forces a passage and hence progress at all higher ranks.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested nested_mesh)
open UV.Recut UV.Recut.SpectralBalance
open WilsonTicks Passage
noncomputable section
open scoped Classical

namespace Grid
variable (G : Grid)

theorem tail_zero : G.tailDemand 0 = G.denominator := by
  simp [tailDemand,Tick]

theorem exact_zero (pos : 0 < G.horizon) : G.exactDemand 0 = 0 := by
  have no (t : G.Tick) (hit : G.paidWithin t) : G.stopsAt t ≠ 0 := by
    obtain ⟨s,e,_⟩ := hit
    have initial : s.cut ∈ Finset.range G.horizon := Finset.mem_range.mpr s.seen
    have fresh : ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index
        s.cut s.cut := by rintro ⟨k,hk,le,_⟩; omega
    have mem := (member_at_cut s.located s.seen (j := s.cut)).mpr ⟨le_rfl,fresh⟩
    have p : 0 < G.copies G.horizon s.time :=
      Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨initial,mem⟩⟩
    rw [e] at p
    exact fun eq => p.ne' (congrArg Fin.val eq)
  unfold exactDemand
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t h
  obtain ⟨_,eq,paid⟩ := Finset.mem_filter.mp h
  exact no t (paid.resolve_right (by simpa using pos.ne)) eq

theorem rank_tail {r : ℕ} (lt : r < G.horizon) :
    G.layer G.horizon r = (G.tailDemand ⟨r+1,Nat.succ_lt_succ lt⟩ : ℝ) := by
  have e (t : G.Tick) : r < G.copies G.horizon t ↔
      (⟨r+1,Nat.succ_lt_succ lt⟩ : Fin (G.horizon+1)) ≤ G.stopsAt t := Iff.rfl
  unfold layer tailDemand
  simp_rw [e]
  simp

/-- Exact support of the tail in the absence of any payment. -/
theorem no_pass_tail (fit : radius G.start ≤ traceRadius)
    (no : ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 G.horizon)
    {r : ℕ} (_le : r ≤ G.horizon) (t : G.Tick) :
    r < G.copies G.horizon t ↔
      t.val ∈ Finset.Ico (addr (G.meshOrder G.index.2) G.start G.horizon)
        (addr (G.meshOrder G.index.2) G.start r) := by
  let v := addr (G.meshOrder G.index.2) G.start
  have ant : Antitone v := addr_anti _ _
  rw [Finset.mem_Ico]
  constructor
  · intro h
    obtain ⟨k,hk,band,rk⟩ := locate h
    exact ⟨(ant (show k+1 ≤ G.horizon from hk)).trans band.1,
      band.2.trans_le (ant rk)⟩
  · rintro ⟨lo,hi⟩
    have ex : ∃ n, v n ≤ t.val := ⟨G.horizon,lo⟩
    have top : Nat.find ex ≤ G.horizon := Nat.find_min' ex lo
    have above : r < Nat.find ex := by
      by_contra! early
      exact hi.not_ge ((ant early).trans (Nat.find_spec ex))
    let k := Nat.find ex - 1
    have eq : k+1 = Nat.find ex := by unfold k; omega
    have hk : k < G.horizon := by omega
    have band : G.band t k := by
      change v (k+1) ≤ t.val ∧ t.val < v k
      exact ⟨by rw [eq]; exact Nat.find_spec ex,
        lt_of_not_ge (Nat.find_min ex (by omega : k < Nat.find ex))⟩
    let s : G.State := ⟨t,k,r,band,hk,by omega⟩
    apply (rank_live fit s hk).mpr
    intro h
    obtain ⟨u,uk,rest⟩ := native_prefix fit (Nat.zero_le s.mark) h
    exact no ⟨u,uk.trans hk,rest⟩

theorem no_pass_length (fit : radius G.start ≤ traceRadius)
    (no : ¬ Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 G.horizon)
    {r : ℕ} (le : r ≤ G.horizon) :
    G.layer G.horizon r =
      (addr (G.meshOrder G.index.2) G.start r : ℝ) -
      addr (G.meshOrder G.index.2) G.start G.horizon := by
  let v := addr (G.meshOrder G.index.2) G.start
  let J := Finset.Ico (v G.horizon) (v r)
  have top : v r ≤ G.denominator :=
    address_fit (radius_positive _) ((radius_anti (Nat.le_add_right _ _)).trans fit)
  have sub : J ⊆ Finset.range G.denominator :=
    fun t h => Finset.mem_range.mpr ((Finset.mem_Ico.mp h).2.trans_le top)
  let f := fun t : ℕ => if t ∈ J then (1:ℝ) else 0
  calc
    _ = ∑ t : Fin G.denominator, f t.val := by
      apply Finset.sum_congr rfl
      intro t _
      exact if_congr (G.no_pass_tail fit no le t) rfl rfl
    _ = ∑ t ∈ Finset.range G.denominator, f t := Fin.sum_univ_eq_sum_range _ _
    _ = ∑ t ∈ J, f t := (Finset.sum_subset sub (fun _ _ miss => if_neg miss)).symm
    _ = (J.card:ℝ) := by
      rw [Finset.sum_congr rfl (show ∀ t ∈ J, f t = 1 from fun _ h => if_pos h)]
      simp
    _ = _ := by rw [show J = Finset.Ico (v G.horizon) (v r) from rfl,
        Nat.card_Ico,Nat.cast_sub (addr_anti _ _ le)]


/-- Once the oldest mark passes at r, cut r itself no longer contributes
to the rank-r tail at any later horizon. -/
theorem hit_length (fit : radius G.start ≤ traceRadius) {r : ℕ}
    (hit : Hit G.group G.slope G.meshOrder G.volumeOrder G.start G.index 0 r) :
    G.layer G.horizon r ≤ (addr (G.meshOrder G.index.2) G.start (r+1) : ℝ) := by
  let v := addr (G.meshOrder G.index.2) G.start
  have above (t : G.Tick) (live : r < G.copies G.horizon t) : t.val < v (r+1) := by
    obtain ⟨k,hk,band,le⟩ := locate live
    have lt : r < k := by
      rcases le.eq_or_lt with e|l
      · subst k
        let s : G.State := ⟨t,r,r,band,hk,le_rfl⟩
        have pay : s.paid := by simpa [State.paid,State.mark,s] using hit
        exact False.elim ((rank_live fit s hk).mp live pay)
      exact l
    exact band.2.trans_le (addr_anti _ _ lt)
  let S := Finset.univ.filter fun t : G.Tick => r < G.copies G.horizon t
  have sub : S.image Fin.val ⊆ Finset.range (v (r+1)) := by
    intro j hj
    obtain ⟨t,h,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (above t (Finset.mem_filter.mp h).2)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ Fin.val_injective,Finset.card_range] at bound
  unfold layer
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast bound

end Grid

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {i : ℕ}

def tailRatio (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (i K r : ℕ) (a : ℕ × ℕ) :=
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  G.layer K r / (G.denominator:ℝ)

theorem address_limit (hm : StrictMono m) (j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => (addr (m a.2) i j:ℝ) / ((m a.2:ℝ)+2))
      nested (𝓝 (radius (i+j))) :=
  (oddScale_tendsto (radius_positive _).le).comp (hm.tendsto_atTop.comp nested_mesh)

theorem no_start_limit (hm : StrictMono m) (fit : radius i ≤ traceRadius)
    (miss : ¬ Starts g slope m o i) {K r : ℕ} (le : r ≤ K) :
    Tendsto (tailRatio g slope m o i K r) nested
      (𝓝 (radius (i+r) - radius (i+K))) := by
  have none : ∀ᶠ a in nested, ¬ Hit g slope m o i a 0 K :=
    not_frequently.mp (fun h => miss ⟨K,h⟩)
  refine ((address_limit (i := i) hm r).sub (address_limit (i := i) hm K)).congr' ?_
  filter_upwards [none] with a no
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  change _ = G.layer G.horizon r / (G.denominator:ℝ)
  rw [G.no_pass_length fit no le,sub_div]
  simp [G,Grid.denominator]

/-- At one rank a strict improvement over the fully occupied interval
is necessary and sufficient. The bound is derived from actual addresses. -/
theorem start_iff_tail (hm : StrictMono m) (fit : radius i ≤ traceRadius) :
    Starts g slope m o i ↔ ∃ r : ℕ, ∃ b < radius (i+r), ∀ K ≥ r,
      ∃ᶠ a in nested, tailRatio g slope m o i K r a ≤ b := by
  constructor
  · rintro ⟨r,h⟩
    have lt : radius (i+(r+1)) < radius (i+r) := by
      rw [← Nat.add_assoc]
      exact sub_pos.mp (tick_pos _)
    obtain ⟨b,bl,bu⟩ := exists_between lt
    refine ⟨r,b,bu,fun K _ => ?_⟩
    apply (h.and_eventually ((address_limit (i := i) hm (r+1)).eventually
      (gt_mem_nhds bl))).mono
    rintro a ⟨hit,small⟩
    let G : Grid := ⟨g,slope,m,o,i,a,K⟩
    have pay := G.hit_length fit hit
    have dp : (0:ℝ) < G.denominator := by unfold Grid.denominator; positivity
    apply (div_le_div_of_nonneg_right pay dp.le).trans
    simpa [G,Grid.denominator] using small.le
  · rintro ⟨r,b,lt,h⟩
    by_contra miss
    obtain ⟨K,kr,small⟩ := ((eventually_ge_atTop r).and
      (radius_small.eventually (gt_mem_nhds (sub_pos.mpr lt)))).exists
    have up : b < radius (i+r) - radius (i+K) := by
      linarith only [small,radius_anti (Nat.le_add_left K i)]
    obtain ⟨_,lo,hi⟩ := ((h K kr).and_eventually
      ((no_start_limit hm fit miss kr).eventually (lt_mem_nhds up))).exists
    exact hi.not_ge lo

/-- The conditioner needs to beat the geometric tail at just one rank.
No prescribed rate for the rest of the clock enters this statement. -/
theorem from_single_rank (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (c : WilsonConditioner g slope m o i)
    (rank : ∀ (L : ℕ) (q : ℝ), 0 < L → 0 ≤ q → q < 1 →
      ∃ r : ℕ, q^(c.clock.depth r / L) < radius (i+r)) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ d, S.Calibrated d) := by
  apply (one_passage_iff hg hs C c).mp
  apply (start_iff_tail hm c.fit).mpr
  obtain ⟨L,q,lp,qn,lt,bound⟩ := c.target.all_ranks
  obtain ⟨r,strict⟩ := rank L q lp qn lt
  refine ⟨r,_,strict,fun K _ => Eventually.frequently ?_⟩
  filter_upwards [c.plans K] with a plan
  obtain ⟨p⟩ := plan
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  have dp : (0:ℝ) < G.denominator := by unfold Grid.denominator; positivity
  exact (div_le_iff₀ dp).mpr (bound (G := G) p c.fit K r le_rfl)

/-- Read the physical layer directly against the terminal histogram,
with no uniform growth assumption on the clock. -/
theorem rank_majorizes {P : Target} {F : Forest P} {scale : Fin F.roots → ℝ}
    {clock : Clock} {G : Grid} (test : RankTest F scale clock G)
    (r : ℕ) (hr : r < G.horizon) :
    G.layer G.horizon r ≤
      ∑ j ∈ Finset.Ici (⟨r+1,Nat.succ_lt_succ hr⟩ : Fin (G.horizon+1)),
        histogram F scale clock G j := by
  rw [G.rank_tail hr]
  exact test.2.2 _

/-- Only the overlap substitution appears in this tail supply. -/
def supplyAfter (P : Target) (F : Forest P) (scale : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (r : ℕ) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (G.horizon+1) => r < j.val),
    histogram F scale clock G j

theorem supply_comparison {P : Target} {F : Forest P} {scale : Fin F.roots → ℝ}
    {clock : Clock} {G : Grid} (test : RankTest F scale clock G)
    (r : ℕ) (hr : r < G.horizon) :
    G.layer G.horizon r ≤ supplyAfter P F scale clock G r := by
  have e : Finset.Ici (⟨r+1,Nat.succ_lt_succ hr⟩ : Fin (G.horizon+1)) =
      Finset.univ.filter (fun j : Fin (G.horizon+1) => r < j.val) := by
    ext j
    simp only [Finset.mem_Ici,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Iff.rfl
  have h := rank_majorizes test r hr
  rwa [e] at h

/-- A single finite rank r witnesses a strict gap. The test at every
other rank is non-strict, and all terms in it are finite sums. -/
theorem native_rank_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (P : Target) (clock : Clock) {r : ℕ} {b : ℝ}
    (bn : 0 ≤ b) (strict : b < radius (i+r))
    (build : ∀ K : ℕ, ∀ᶠ a in nested,
      let G : Grid := ⟨g,slope,m,o,i,a,K⟩
      ∃ (F : Forest P) (scale : Fin F.roots → ℝ), (∀ z, 0 ≤ scale z) ∧
        RankTest F scale clock G ∧
        (r < K → supplyAfter P F scale clock G r ≤ b*G.denominator)) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  have grids : ∀ K : ℕ, ∀ᶠ a in nested, Feasible P clock ⟨g,slope,m,o,i,a,K⟩ := by
    intro K
    filter_upwards [build K] with a h
    obtain ⟨forest,scale,nn,test,_⟩ := h
    exact (feasible_iff_rank_test P clock _ fit).mpr ⟨forest,scale,nn,test⟩
  let c := ofFeasible P clock fit grids
  apply (one_passage_iff hg hs C c).mp
  refine (start_iff_tail hm fit).mpr ⟨r,b,strict,?_⟩
  intro K le
  apply Eventually.frequently
  filter_upwards [build K] with a h
  let G : Grid := ⟨g,slope,m,o,i,a,K⟩
  obtain ⟨forest,scale,nn,test,price⟩ := h
  have dp : (0:ℝ) < G.denominator := by unfold Grid.denominator; positivity
  apply (div_le_iff₀ dp).mpr
  rcases le.eq_or_lt with eq|lt
  · have zero : G.layer K r = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have bound : G.copies K t ≤ K :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact if_neg (not_lt.mpr (bound.trans_eq eq.symm))
    rw [zero]
    exact mul_nonneg bn dp.le
  exact (supply_comparison test r lt).trans (price lt)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
