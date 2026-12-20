import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonRawEntry
/-! # First-entry accounting with an unrestricted initial delay -/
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

variable (clock : Clock)

theorem rank_budget (i K : ℕ) :
    (∑ k ∈ Finset.range K, tick (i+k) * F.rankAt b clock i k) ≤
      ∑ d ∈ Finset.range K, F.released b clock d := by
  let U := F.released b clock
  let B (d k : ℕ) := min (U d) (radius (i+k))
  have row (k : ℕ) (hk : k ∈ Finset.range K) :
      tick (i+k) * F.rankAt b clock i k ≤
        ∑ d ∈ Finset.range K, (B d k - B d (k+1)) := by
    let ex : ∃ d : ℕ, k < d ∨ U d < radius (i+k) :=
      ⟨k+1,Or.inl (Nat.lt_succ_self _)⟩
    have le : Nat.find ex ≤ K :=
      (Nat.find_min' ex (Or.inl (Nat.lt_succ_self _))).trans (Finset.mem_range.mp hk)
    have each (d) (mem : d ∈ Finset.range (Nat.find ex)) :
        B d k - B d (k+1) = tick (i+k) := by
      have ge : radius (i+k) ≤ U d := le_of_not_gt fun lt =>
        Nat.find_min ex (Finset.mem_range.mp mem) (Or.inr lt)
      unfold B tick
      rw [min_eq_right ge,min_eq_right ((radius_anti (Nat.add_le_add_left
        (Nat.le_succ k) i)).trans ge),Nat.add_assoc]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le)
      (fun d _ _ => sub_nonneg.mpr (min_le_min_left (U d)
        (radius_anti (Nat.add_le_add_left (Nat.le_succ k) i)))))
    rw [Finset.sum_congr rfl each,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    exact le_rfl
  apply (Finset.sum_le_sum row).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro d _
  rw [Finset.sum_range_sub' (B d)]
  exact (sub_le_self _ (le_min (F.released_nn b clock d)
    (radius_positive _).le)).trans (min_le_left _ _)

theorem rank_series (i : ℕ) :
    Summable (fun k => tick (i+k) * F.rankAt b clock i k) := by
  apply summable_of_sum_range_le (fun k => mul_nonneg (tick_pos (i+k)).le
      (Nat.cast_nonneg _)) (c := ∑' d, F.released b clock d)
  exact fun K => (F.rank_budget b clock i K).trans
    ((F.release_series b clock).sum_le_tsum _ (fun d _ => F.released_nn b clock d))

/-- Only the first crossing of the currently requested mark matters. -/
theorem record_owner (k : ℕ) (active : F.rankAt b clock i k ≤ k) :
    ∃ l ≤ k, F.fresh b clock i l ∧ k - F.rankAt b clock i k ≤ l - F.rankAt b clock i l := by
  let ex : ∃ l, F.rankAt b clock i l ≤ l ∧
      k - F.rankAt b clock i k ≤ l - F.rankAt b clock i l := ⟨k,active,le_rfl⟩
  obtain ⟨ok,ge⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,Nat.find_min' ex ⟨active,le_rfl⟩,⟨ok,?_⟩,ge⟩
  intro y lt small
  exact lt_of_not_ge fun bad => Nat.find_min ex lt ⟨small,ge.trans bad⟩

theorem delayed_count (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {N : ℕ}
    (later : ∀ l ≥ N, F.fresh b clock i l →
      ∀ᶠ a in nested, Hit g slope m o i a (l-F.rankAt b clock i l) l)
    (k : ℕ) :
    count C.law i (k+1) ≤ (F.rankAt b clock i k : ℝ) + (N+2 : ℝ) := by
  let d := F.rankAt b clock i k
  by_cases short : k ≤ d + N
  · apply (elementary C.law i (k+1)).trans
    have h : (k:ℝ) ≤ (F.rankAt b clock i k:ℝ) + N := by exact_mod_cast short
    push_cast
    linarith
  have hi : d < k := by omega
  obtain ⟨l,lk,fresh,ge⟩ := F.record_owner b clock k hi.le
  have big : N ≤ l := by change k-d ≤ _ at ge; omega
  obtain ⟨a,hit,cap⟩ := ((later l big fresh).and (grid_count C hs fit k)).exists
  have yes (j : ℕ) (hj : j ≤ k-d) : Hit g slope m o i a j k := by
    obtain ⟨u,ul,pass⟩ := native_prefix fit (hj.trans ge) hit
    exact ⟨u,ul.trans_le lk,pass⟩
  let U := unpaid g slope m o i a
  have split : (∑ j ∈ Finset.range (k+1), U j k) ≤ (d:ℝ) := by
    rw [show k+1=k-d+1+d by omega,Finset.sum_range_add]
    have zero : (∑ j ∈ Finset.range (k-d+1), U j k) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact if_pos (yes j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    rw [zero,zero_add]
    have one (j : ℕ) (_ : j ∈ Finset.range d) : U (k-d+1+j) k ≤ 1 := by
      unfold U unpaid
      split <;> norm_num
    simpa using Finset.sum_le_sum one
  exact cap.trans ((add_le_add_left split 2).trans (by
    change (d:ℝ)+2 ≤ (d:ℝ)+((N:ℝ)+2)
    gcongr
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem delayed_series (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) {N : ℕ}
    (later : ∀ l ≥ N, F.fresh b clock i l →
      ∀ᶠ a in nested, Hit g slope m o i a (l-F.rankAt b clock i l) l) :
    Summable (fun k => tick (i+k)*count C.law i k) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le _ _
    ((F.rank_series b clock i).add ((ticks_sum i).mul_right ((N:ℝ)+2)))
  · intro k
    exact mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun j _ => (bounds C.law i j _).1)
  · intro k
    simp only [← mul_add,← Nat.add_assoc]
    exact mul_le_mul (adjacent_ticks (i+k)).1 (F.delayed_count b clock C hs fit later k)
      (Finset.sum_nonneg fun j _ => (bounds C.law i j _).1) (tick_pos _).le

theorem late_transfer (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (initial : traceRadius ≤ F.released b clock 0) (nz : S.spectrum ≠ 0)
    (gain : ∀ᶠ k in atTop, F.fresh b clock i k →
      ∀ᶠ a in nested, F.gainAt b clock g slope m o i k a) :
    Starts g slope m o i ∧
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  obtain ⟨cut,_,_,_,spectralRead,_⟩ := S.pair.spectral
  have p : 0 < S.timeRead (radius i) := by
    rw [spectralRead _ (radius_positive _)]
    exact read_pos cut nz (radius_positive _)
  obtain ⟨N,small⟩ := (radius_small.eventually (gt_mem_nhds p)).exists
  obtain ⟨M,all⟩ := eventually_atTop.1 gain
  have paid : Summable (fun k => tick (i+k)*count C.law i k) := by
    apply F.delayed_series b clock C hs fit (N := max M (N+1))
    intro k big fresh
    have le : N ≤ k-1 := by omega
    have lt := (radius_anti le).trans_lt (lt_of_lt_of_le small
      (limit_order S.pair.axial hs (radius_positive _) (radius_anti (Nat.le_add_right i (k-1)))).2)
    have sm := (radius_anti (Nat.le_add_right i (k-1))).trans fit
    have vis := (UV.fixed S.pair.axial (radius_positive _) (sm.trans_lt radius_lt)).eventually
      (lt_mem_nhds lt)
    have pos := F.rank_pos b clock fit initial k
    filter_upwards [pair_eventually S.pair.axial sm 1,vis,all k (by omega) fresh] with a ord low cmp
    refine ⟨k-1,by omega,by omega,ord.1,low.le,?_⟩
    simp only [UV.sample,atTime,read]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left cmp (sq_nonneg _)
  obtain ⟨k,hk⟩ := Survivor.every_exit C fit ((Survivor.swap C.law i).mp paid) 0
  refine ⟨⟨k+1,(caught_placed C fit (ReCut.exits_iff.mp hk).2).frequently⟩,?_⟩
  apply (Transport.adaptive_complete hg hs C fit).mp
  apply (Transport.adaptive_iff C fit).mp
  refine ⟨∑' k, tick (i+k)*count C.law i k,?_⟩
  rintro _ ⟨K,rfl⟩
  exact paid.sum_le_tsum _ (fun k _ =>
    mul_nonneg (tick_pos _).le (Finset.sum_nonneg fun j _ => (bounds C.law i j k).1))

end Forest
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
