import Foundations.Substitutions.WilsonTick.RavelCloverNativeLocalMean

/-! # Pointwise reconstruction on generic pairs in the original order of limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H : Points 2 → ℂ} {z : Points 2}

theorem separated (hz : genericPair z) : z ∈ WilsonFamily.separated 2 := by
  have ne : z 1 ≠ z 0 := by
    intro e
    have h := hz timeAxis
    simp only [axisGap,e,sub_self,abs_zero] at h
    exact lt_irrefl _ h
  change Function.Injective (fun i => z i)
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (ne h.symm).elim
  · exact (ne h).elim
  · rfl

def Close (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (z : Points 2)
    (r ε : ℝ) (b : ℂ) : Prop :=
  ∀ᶠ a in nested, ∀ x : Pairs g slope (m a.2) (o a.1),
    whereAt g slope (m a.2) (o a.1) x ∈ Metric.ball z r →
    dist (obs g slope (m a.2) (o a.1) x) b < ε

def PointLimit (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (z : Points 2) (b : ℂ) :=
  ∀ ε > 0, ∃ r > 0, Close g slope m o z r ε b

private theorem divide {x y : ℂ} {a ε : ℝ} (ha : 0 < a)
    (b : dist ((a:ℂ)*x) y ≤ a*ε) : dist x (y/a) ≤ ε := by
  rw [dist_eq_norm] at *
  rw [← mul_div_cancel_left₀ x (Complex.ofReal_ne_zero.mpr ha.ne'), ← sub_div,
    norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le,div_le_iff₀ ha,mul_comm ε]
  exact b

theorem close_average (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (P : PairLimit g slope m hm o H)
    (hz : genericPair z) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ d : ℝ, d ≤ r → ∀ w : LocalTest z d,
      Close g slope m o z r ε (average w H) := by
  obtain ⟨r,rp,osc⟩ := oscillation hg hs L R hz (half_pos he)
  refine ⟨r,rp,fun d le w => ?_⟩
  filter_upwards [osc,(mass_limit P w).eventually (lt_mem_nhds zero_lt_one),
    Metric.tendsto_nhds.mp (local_average P w) _ (half_pos he)] with a c hp small x hx
  have b := weighted_bound g slope (m a.2) (o a.1) w x
    (fun y hy => c x y hx (Metric.ball_subset_ball le hy))
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt (divide hp b) small).trans_eq (add_halves ε))

theorem close_compare (P : PairLimit g slope m hm o H) (hz : genericPair z)
    {r d ε η : ℝ} {b c : ℂ} (hr : 0 < r) (hd : 0 < d)
    (u : Close g slope m o z r ε b) (v : Close g slope m o z d η c) :
    dist b c < ε + η := by
  obtain ⟨w⟩ := local_test_exists (separated hz) (lt_min hr hd)
  obtain ⟨a,⟨x,hx⟩,h1,h2⟩ := ((mass_witness P w).and (u.and v)).exists
  have s := h1 x (Metric.ball_subset_ball (min_le_left _ _) hx)
  have t := h2 x (Metric.ball_subset_ball (min_le_right _ _) hx)
  rw [dist_comm] at s
  exact (dist_triangle _ _ _).trans_lt (add_lt_add s t)

theorem point_limit (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (P : PairLimit g slope m hm o H)
    (hz : genericPair z) :
    ∃ b : ℂ, PointLimit g slope m o z b ∧
      ∀ ε > 0, ∃ r > 0, ∀ d : ℝ, d ≤ r → ∀ w : LocalTest z d, dist (average w H) b < ε := by
  let e := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have pos (n) : 0 < e n := by unfold e; positivity
  have lim : Tendsto e atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  choose r rp near using fun n => close_average hg hs L R P hz (pos n)
  let w := fun n => Classical.choice (local_test_exists (separated hz) (rp n))
  let b := fun n => average (w n) H
  have bound (n) : Close g slope m o z (r n) (e n) (b n) := near n _ le_rfl (w n)
  have ca : CauchySeq b := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (half_pos he)))
    exact ⟨N,fun i hi j hj => (close_compare P hz (rp i) (rp j) (bound i) (bound j)).trans_le
      ((add_le_add (hN i hi).le (hN j hj).le).trans_eq (add_halves _))⟩
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete ca
  have limit : PointLimit g slope m o z v := by
    intro ε he
    obtain ⟨n,hn,bn⟩ := ((lim.eventually (gt_mem_nhds (half_pos he))).and
      (Metric.tendsto_nhds.mp hv _ (half_pos he))).exists
    refine ⟨r n,rp n,?_⟩
    filter_upwards [bound n] with a h x hx
    exact (dist_triangle _ (b n) _).trans_lt
      ((add_lt_add ((h x hx).trans hn) bn).trans_eq (add_halves _))
  refine ⟨v,limit,fun ε he => ?_⟩
  obtain ⟨s,sp,y⟩ := limit _ (half_pos he)
  obtain ⟨t,tp,h⟩ := close_average hg hs L R P hz (half_pos he)
  exact ⟨t,tp,fun d hd u => (close_compare P hz tp sp (h d hd u) y).trans_eq (add_halves _)⟩


end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.point_limit
