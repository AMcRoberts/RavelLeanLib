import Foundations.Substitutions.WilsonTick.RavelCloverNativeContinuous

/-! # From observed continuum variation to positive spectral weight -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open PhaseDifference (LocalTest local_test_exists)
variable {hm : StrictMono m} {H K : Points 2 → ℂ}

theorem placed_window (L : Joint g slope m o F G)
    (P : PairLimit g slope m hm o H) (k : PairFunction g slope m o H K)
    {z : Points 2} (hz : genericPair z) {s t ε : ℝ}
    (lo : ∀ i, 2*s < axisGap z i) (hi : ∀ i, axisGap z i < t/2) (he : 0 < ε) :
    ∀ᶠ a in nested, ∃ w : Pairs g slope (m a.2) (o a.1),
      interior (g := g) (slope := slope) (N := m a.2) (p := o a.1) s t (w 1-w 0) ∧
      dist (obs g slope (m a.2) (o a.1) w) (K z) < ε := by
  have near (i : Axis) : ∀ᶠ y in 𝓝 z, 2*s < axisGap y i ∧ axisGap y i < t/2 := by
    have c : ContinuousAt (fun y => axisGap y i) z := by unfold axisGap; fun_prop
    exact c.eventually (Ioo_mem_nhds (lo i) (hi i))
  obtain ⟨r,rp,b⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr near)
  obtain ⟨d,dp,e⟩ := k.lattice z hz ε he
  obtain ⟨u⟩ := local_test_exists (separated hz) (lt_min rp dp)
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (L.volumeMono.tendsto_atTop.comp nested_volume)
  filter_upwards [mass_witness P u,e,big.eventually_ge_atTop t] with a ha close room
  obtain ⟨w,hw⟩ := ha
  have small := lt_min_iff.mp (Metric.mem_ball.mp hw)
  refine ⟨w,?_,close w (Metric.mem_ball.mpr small.2)⟩
  intro i
  obtain ⟨v,h⟩ := b (Metric.mem_ball.mpr small.1) i
  let q := axisGap (whereAt g slope (m a.2) (o a.1) w) i
  change q < t/2 at h
  change 2*s < q at v
  change t ≤ (o a.1:ℝ) at room
  have eq := physical_gap (g := g) (slope := slope) (N := m a.2) (p := o a.1) w i
  change min q |2*((o a.1:ℝ)+1)-q| = _ at eq
  rw [min_eq_left (le_trans (by linarith) (le_abs_self _))] at eq
  rw [eq] at v h
  have pos : 0 < (m a.2:ℝ)+2 := by positivity
  exact ⟨(le_div_iff₀ pos).mp v.le,(div_le_iff₀ pos).mp h.le⟩

theorem observed (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (P : PairLimit g slope m hm o H) (k : PairFunction g slope m o H K)
    {x y : Points 2} (hx : genericPair x) (hy : genericPair y) (ne : K x ≠ K y) :
    ∃ s > 0, ∃ t > s, Distinction g slope m o s t (dist (K x) (K y)/2) := by
  obtain ⟨i,_,mi⟩ := Finset.univ.exists_min_image
    (fun j => min (axisGap x j) (axisGap y j)) Finset.univ_nonempty
  obtain ⟨j,_,ma⟩ := Finset.univ.exists_max_image
    (fun j => max (axisGap x j) (axisGap y j)) Finset.univ_nonempty
  let s := min (axisGap x i) (axisGap y i)/4
  let t := 4 * (max (axisGap x j) (axisGap y j) + s)
  have sp : 0 < s := div_pos (lt_min (hx i) (hy i)) (by norm_num)
  have low (l : Axis) : 2*s < axisGap x l ∧ 2*s < axisGap y l := by
    apply lt_min_iff.mp
    exact lt_of_lt_of_le (by unfold s; linarith [lt_min (hx i) (hy i)]) (mi l (Finset.mem_univ l))
  have high (l : Axis) : axisGap x l < t/2 ∧ axisGap y l < t/2 := by
    apply max_lt_iff.mp
    exact lt_of_le_of_lt (ma l (Finset.mem_univ l))
      (by unfold t; linarith [hx j, le_max_left (axisGap x j) (axisGap y j)])
  refine ⟨s,sp,t,by linarith [(low j).1,(high j).1],?_⟩
  have ep := div_pos (dist_pos.mpr ne) (by norm_num : (0:ℝ) < 4)
  apply Eventually.frequently
  filter_upwards [placed_window L P k hx (fun l => (low l).1) (fun l => (high l).1) ep,
    placed_window L P k hy (fun l => (low l).2) (fun l => (high l).2) ep,
    (L.meshMono.tendsto_atTop.comp nested_mesh).eventually (translate hg hs)] with a ax ay e
  obtain ⟨w,iw,cw⟩ := ax
  obtain ⟨v,iv,cv⟩ := ay
  refine ⟨w 1-w 0,v 1-v 0,iw,iv,?_⟩
  simp only [Function.comp_apply] at e
  let f := obs g slope (m a.2) (o a.1)
  have h : dist (K x) (K y)/2 ≤ dist (f w) (f v) := by
    change dist (f w) _ < _ at cw
    change dist (f v) _ < _ at cv
    rw [dist_comm] at cw
    linarith [dist_triangle (K x) (f w) (K y), dist_triangle (f w) (f v) (K y)]
  unfold f at h
  conv_rhs at h => rw [e _ w,e _ v,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact h

theorem positive_weight (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (P : PairLimit g slope m hm o H)
    (k : PairFunction g slope m o H K) {x y : Points 2}
    (hx : genericPair x) (hy : genericPair y) (ne : K x ≠ K y) :
    0 < ρ (Ioi 0) := by
  obtain ⟨s,sp,t,st,h⟩ := observed hg hs L P k hx hy ne
  obtain ⟨cut,hn,_,_,read,_⟩ := R
  apply (strict_energy hn cut sp st).mp
  rw [← read s sp,← read t (sp.trans st)]
  exact strict_drop hs L sp st (half_pos (dist_pos.mpr ne)) h

open scoped InnerProductSpace

theorem observable_carrier (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) (P : PairLimit g slope m hm o H)
    (k : PairFunction g slope m o H K) {x y : Points 2}
    (hx : genericPair x) (hy : genericPair y) (ne : K x ≠ K y) :
    ∃ s : ℝ, ∃ sp : 0 < s,
    ∃ cut : HasEnergyCutoffs ρ, ∃ hn : ρ (Iio 0) = 0, ∃ d : TraceSpace ρ,
      d ∈ mobile hn ∧ (dist (K x) (K y)/2)^2 ≤ 32*G s*(inner ℂ (traceState cut (half_pos sp)) d).re ∧
      ∀ u : ℝ, ∀ hu : 0 < u,
        (0 < ‖evolve hn hu.le d‖ ∧ ‖evolve hn hu.le d‖ < ‖d‖) ∧
        ∀ a : ℝ, ∀ ha : 0 < a, ∀ v : ℝ, ∀ hv : 0 < v,
          ∃ n : ℕ, inner ℂ (increment hn cut ha hv n) (evolve hn hu.le d) ≠ 0 := by
  obtain ⟨s,sp,t,st,h⟩ := observed hg hs L P k hx hy ne
  exact ⟨s,sp,survival hs L R sp st (half_pos (dist_pos.mpr ne)) h⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.observable_carrier
