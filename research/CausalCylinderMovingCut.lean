import research.CausalCylinderLocalWords

namespace NativePisotInterface.Singular.Past.Wilson
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise
open UV.Recut (radius radius_small radius_positive)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {N p k : ℕ}

def coveredSite (v : Letters (k+1)) (N p : ℕ) (r : ℝ) (x : Points (k+1)) :=
  ∃ i, SingleScale (promote ∘ v) i ∧
    (AnyCut (promote ∘ v) i p r x ∨ Mobile i p r (tickPad N) x)

def certified (g : GaugeGroup) (slope : ℝ) (N n : ℕ) : Prop :=
  ∀ k ≤ n, ∀ v : Letters (k+1), ∀ p, ∀ z : Sites g slope N p (k+1),
    coveredSite v N p (min traceRadius (radius n)) (locate (family g slope) N p z) →
    ‖entry g slope v N p z‖ ≤ radius n

theorem level_ready (hg : g.IsSimple) (hs : 0 < slope) (n : ℕ) :
    ∀ᶠ N in atTop, certified g slope N n := by
  have rp := lt_min radius_pos (radius_positive n)
  have fit := min_le_left traceRadius (radius n)
  unfold certified
  apply (eventually_all_finite (Set.finite_Iic n)).mpr
  intro k _
  rw [eventually_all]
  intro v
  have anchors : ∀ᶠ N in atTop, ∀ i, SingleScale (promote ∘ v) i →
      ∀ p, ∀ z : Sites g slope N p (k+1),
      (AnyCut (promote ∘ v) i p (min traceRadius (radius n)) (locate (family g slope) N p z) ∨
       Mobile i p (min traceRadius (radius n)) (tickPad N) (locate (family g slope) N p z)) →
       ‖entry g slope v N p z‖ ≤ radius n := by
    rw [eventually_all]
    intro i
    by_cases single : SingleScale (promote ∘ v) i
    · filter_upwards [mobile_vanish hg hs single rp fit (radius_positive n),
        padded_zero hg hs single rp fit (radius_positive n)] with N a b _ p z hit
      exact hit.elim (a p z) (b p z)
    exact Eventually.of_forall fun _ h => (single h).elim
  filter_upwards [anchors] with N all p z hit
  obtain ⟨i,one,h⟩ := hit
  exact all i one p z h

/-- The largest certified order up to the current mesh. It is shared
by all volumes, orientations and tests. -/
def orderAt (g : GaugeGroup) (slope : ℝ) (N : ℕ) :=
  Nat.findGreatest (certified g slope N) N

theorem order_grows (hg : g.IsSimple) (hs : 0 < slope) :
    Tendsto (orderAt g slope) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop n,level_ready hg hs n] with N ge ok
  exact Nat.le_findGreatest ge ok

def margin (g : GaugeGroup) (slope : ℝ) (N : ℕ) :=
  min traceRadius (radius (orderAt g slope N))

theorem margin_limit (hg : g.IsSimple) (hs : 0 < slope) :
    Tendsto (margin g slope) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun N => lt_min radius_pos (radius_positive _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (radius_small.comp (order_grows hg hs))
    (fun N => (lt_min radius_pos (radius_positive _)).le) (fun N => min_le_right _ _)

theorem moving_cut (hg : g.IsSimple) (hs : 0 < slope) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ v : Letters (k+1), ∀ p, ∀ z : Sites g slope N p (k+1),
      coveredSite v N p (margin g slope N) (locate (family g slope) N p z) →
      ‖entry g slope v N p z‖ ≤ radius (orderAt g slope N) := by
  filter_upwards [level_ready hg hs 0,(order_grows hg hs).eventually_ge_atTop k]
    with N zero le
  have best : certified g slope N (orderAt g slope N) :=
    Nat.findGreatest_spec (Nat.zero_le N) zero
  exact best k le


open CloverNative.Assembly CloverSplit
variable {m o : ℕ → ℕ}

def inside (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1)) (N p : ℕ) :=
  (Finset.univ : Finset (Sites g slope N p (k+1))).filter fun z =>
    coveredSite v N p (margin g slope N) (locate (family g slope) N p z)

theorem absolute_moving (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) (t : WilsonFamily.SeparatedTest (k+1))
    (w : ℕ × ℕ → Letters (k+1)) :
    Tendsto (fun a : ℕ × ℕ => ∑ z ∈ inside g slope (w a) (m a.2) (o a.1),
      ‖contribution g slope (w a) t (m a.2) (o a.1) z‖) CloverSplit.nested (𝓝 0) := by
  obtain ⟨B,bp,cap⟩ := WordBudget.test_bound g slope hm ho t
  have growth := hm.tendsto_atTop.comp nested_mesh
  have lim := (radius_small.comp ((order_grows hg hs).comp growth)).const_mul B
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun a => Finset.sum_nonneg fun z _ => norm_nonneg _) ?_
  filter_upwards [cap,growth.eventually (moving_cut hg hs k)] with a bd point
  have total := mul_le_mul_of_nonneg_right bd (radius_positive (orderAt g slope (m a.2))).le
  rw [Finset.sum_mul] at total
  refine le_trans ?_ total
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => mul_nonneg (norm_nonneg _) (radius_positive _).le))
  intro z mem
  unfold contribution
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (point _ _ _ (Finset.mem_filter.mp mem).2) (norm_nonneg _)


/-- With the same moving cut, all nonzero clipping thresholds give
exact equality on the signed tail and each annular summand. -/
theorem tail_off_cut (hg : g.IsSimple) (hs : 0 < slope) (k : ℕ) :
    ∀ᶠ N in atTop, ∀ v : Letters (k+1), ∀ p, ∀ t : WilsonFamily.SeparatedTest (k+1),
    ∀ K : ℕ, 1 ≤ K →
    (∀ u : Points (k+1) → ℂ, highPart g slope v t u K N p =
      ∑ z ∈ (inside g slope v N p)ᶜ,
        if (K:ℝ) < ‖entry g slope v N p z‖ then
          u (locate (family g slope) N p z) * contribution g slope v t N p z else 0) ∧
    ∀ L : ℕ, 1 ≤ L → ∀ z ∈ inside g slope v N p,
      WordBudget.band g slope v t K L N p z = 0 := by
  filter_upwards [moving_cut hg hs k,
    (radius_small.comp (order_grows hg hs)).eventually (gt_mem_nhds one_pos)]
    with N point small v p t K kp
  have le (z) (mem : z ∈ inside g slope v N p) (n : ℕ) (np : 1 ≤ n) :
      ‖entry g slope v N p z‖ ≤ (n:ℝ) :=
    (point v p z (Finset.mem_filter.mp mem).2).trans
      (small.le.trans (Nat.one_le_cast.mpr np))
  constructor
  · intro u
    unfold highPart
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    exact if_neg (not_lt.mpr (le z (by simpa using hz) K kp))
  intro L lp z mem
  unfold WordBudget.band Wordwise.clip
  rw [if_pos (le z mem K kp),
    if_pos (le z mem L lp),sub_self,mul_zero]

end
end NativePisotInterface.Singular.Past.Wilson
#print axioms NativePisotInterface.Singular.Past.Wilson.margin_limit
#print axioms NativePisotInterface.Singular.Past.Wilson.moving_cut
#print axioms NativePisotInterface.Singular.Past.Wilson.absolute_moving
#print axioms NativePisotInterface.Singular.Past.Wilson.tail_off_cut
