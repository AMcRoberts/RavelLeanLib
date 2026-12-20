import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseCenter

/-! # Removing pair witnesses with the established Wilson separation weights -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

theorem weight_floor (t : WilsonFamily.SeparatedTest d) (W : Points d → ℂ)
    (cw : Continuous W) (nz : ∀ x ∈ tsupport t, W x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ tsupport t, c ≤ ‖W x‖ := by
  by_cases h : (tsupport t).Nonempty
  · obtain ⟨x,hx,lo⟩ := t.hasCompactSupport.isCompact.exists_isMinOn h cw.norm.continuousOn
    exact ⟨_,norm_pos_iff.mpr (nz x hx),fun y hy => lo hy⟩
  exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem weight_control (hm : StrictMono m) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (W : ℕ → Points d → ℂ) (V : Points d → ℂ) (cw : ∀ p, Continuous (W p))
    (cv : Continuous V)
    (nz : ∀ p, (family g slope).suitable p t → ∀ x ∈ tsupport t, W p x ≠ 0)
    (nv : ∀ x ∈ tsupport t, V x ≠ 0)
    (stable : ∀ᶠ i in atTop, ∀ x ∈ tsupport t, W (o i) x = V x)
    (bound : ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p x,
      ‖W p (locate (family g slope) N p x) * entry g slope a N p x‖ ≤ B) :
    Tight g slope m o a t := by
  obtain ⟨B,_,cap⟩ := bound
  have vanish {c : ℝ} (cp : 0 < c) :
      ∀ᶠ K : ℕ in atTop, ∀ᶠ j in atTop, ∀ p, (∀ x ∈ tsupport t, c ≤ ‖W p x‖) →
        tailMass g slope a t K (m j) p = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (B/c)] with K hi
    filter_upwards [hm.tendsto_atTop.eventually cap] with j h p lo
    apply Finset.sum_eq_zero
    intro x _
    let y := locate (family g slope) (m j) p x
    by_cases hy : y ∈ tsupport t
    · have f : ‖W p y‖ * ‖entry g slope a (m j) p x‖ ≤ B := by
        rw [← norm_mul]; exact h p x
      have z : ‖entry g slope a (m j) p x‖ ≤ B/c :=
        (le_div_iff₀' cp).mpr ((mul_le_mul_of_nonneg_right (lo _ hy) (norm_nonneg _)).trans f)
      exact if_neg (not_lt_of_ge (z.trans hi))
    have wz : Recut.testWeights g slope t (m j) p x = 0 := by
      change ((family g slope).mesh (m j) : ℂ)^(4*d) * t y = 0
      rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    simp [contribution,wz]
  constructor
  · intro p hp ε ep
    obtain ⟨c,cp,lc⟩ := weight_floor t _ (cw p) (nz p hp)
    filter_upwards [vanish cp] with K h
    filter_upwards [h] with j e
    exact (e p lc).trans_le ep.le
  intro ε ep
  obtain ⟨c,cp,lc⟩ := weight_floor t _ cv nv
  filter_upwards [vanish cp] with K h
  filter_upwards [stable] with i same
  filter_upwards [h] with j e
  exact (e _ (fun x hx => by rw [same x hx]; exact lc x hx)).trans_le ep.le

theorem clover_two (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (t : WilsonFamily.SeparatedTest 2) :
    Tight g slope m o (fun _ => none) t := by
  apply weight_control hm _ t (fun p x => (boxWeight p x : ℂ)) (fun x => (spaceWeight x : ℂ))
    (fun p => Complex.continuous_ofReal.comp (boxWeight_cont p))
    (Complex.continuous_ofReal.comp spaceWeight_cont)
    (fun p hp => boxWeight_ne (g := g) (slope := slope) (p := p) (t := t) hp)
    (spaceWeight_ne t)
  · exact (boxWeight_stable t ho).mono fun i h x hx => congrArg Complex.ofReal (h x hx)
  obtain ⟨B,bp,b⟩ := kernel_bound hg hs
  refine ⟨B,bp,?_⟩
  filter_upwards [b] with N h p x
  exact h p x

theorem trace_two (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m) (ho : StrictMono o)
    (t : WilsonFamily.SeparatedTest 2) (ht : apartTime t) :
    Tight g slope m o (fun _ => traceLetter) t := by
  apply weight_control hm _ t clockWeight openClock clockWeight_cont openClock_cont
    (fun p hp => clockWeight_ne (g := g) (slope := slope) (p := p) ht hp)
    (openClock_ne ht)
  · obtain ⟨B,b⟩ := t.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      clock_continuous.continuousOn
    filter_upwards [(tendsto_natCast_atTop_atTop.comp ho.tendsto_atTop).eventually_gt_atTop B]
      with j hj x hx
    change B < (o j:ℝ) at hj
    have u := (le_abs_self _).trans (show |clockDistance x| ≤ B from b x hx)
    rw [clockWeight,clockRadius,min_eq_left
      (show clockDistance x ≤ 2*((o j:ℝ)+1)-clockDistance x by linarith)]
    rfl
  exact critical_pair_bound hg hs

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
