import Foundations.Substitutions.WilsonTick.RavelClockSmear

/-! # One pair of refinements for the full weighted two-point distribution -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

private def pairL1 (t : PairTest) : Points 2 →₁[volume] ℂ :=
  (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).toL1 t

private theorem pairL1_dist (s t : PairTest) :
    dist (pairL1 s) (pairL1 t) = ‖∫ x, ((‖(s-t) x‖ : ℝ) : ℂ)‖ := by
  have hi : Integrable (fun x => s x - t x) volume :=
    (s.continuous.sub t.continuous).integrable_of_hasCompactSupport
      (s.hasCompactSupport.sub t.hasCompactSupport)
  rw [dist_eq_norm, integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  change ‖hi.toL1 _‖ = ∫ x, ‖s x - t x‖
  rw [Integrable.norm_toL1_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]

private theorem dense_box (p : ℕ) :
    ∃ S : Set (PairTest), S.Countable ∧
      ∀ t : PairTest, inBox p t → ∀ δ : ℝ, 0 < δ →
        ∃ s ∈ S, inBox p s ∧ dist (pairL1 t) (pairL1 s) < δ := by
  classical
  let T := {t : PairTest // inBox p t}
  let f (t : T) := pairL1 t.val
  have : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : MeasurableSpace.CountablyGenerated (Points 2) := BorelSpace.countablyGenerated
  have : SigmaFinite (volume : Measure (Points 2)) := by infer_instance
  have : MeasureTheory.IsSeparable (volume : Measure (Points 2)) :=
    isSeparable_of_sigmaFinite _
  have : SecondCountableTopology (Points 2 →₁[volume] ℂ) := Lp.SecondCountableTopology
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Set.range f)
  choose pick hpick using fun y : Set.range f => y.property
  refine ⟨(fun y => (pick y).val) '' D, hD.image _, fun t ht δ hδ => ?_⟩
  obtain ⟨y,hyδ,hy⟩ := Metric.dense_iff.mp hd ⟨f ⟨t,ht⟩,Set.mem_range_self _⟩ δ hδ
  refine ⟨(pick y).val, ⟨y,hy,rfl⟩,(pick y).property,?_⟩
  change dist (f ⟨t,ht⟩) (f (pick y)) < δ
  rw [hpick]
  exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hyδ)


variable (W : PairKernel g slope)

private theorem pairKernel_close (bd : PairBound W) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t s : PairTest, dist (pairL1 t) (pairL1 s) < δ →
      ∀ p, inBox p t → inBox p s →
        ∀ᶠ N in atTop, dist (kernelSmear W N p t) (kernelSmear W N p s) ≤ ε := by
  obtain ⟨K,hK,bound⟩ := pairKernel_control W bd
  let δ := ε / (2*(K+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun t s hts p ht hsp => ?_⟩
  have sub : inBox p (t-s) := by
    intro x hx
    have h : x ∈ tsupport (fun x => t x - s x) := hx
    rcases tsupport_sub t s h with h|h
    · exact ht x h
    · exact hsp x h
  filter_upwards [bound (t-s) p sub δ hd] with N hn
  rw [dist_eq_norm,← kernel_sub]
  apply hn.trans
  rw [← pairL1_dist]
  have prod : δ * (2*(K+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith

theorem pairKernel_limits (bd : PairBound W) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ row : PairTest → ℕ → ℂ,
      (∀ t p, inBox p t →
        Tendsto (fun N => kernelSmear W (m (φ N)) p t) atTop (𝓝 (row t p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ t, ∃ z, Tendsto (fun j => row t (p (q j))) atTop (𝓝 z) := by
  classical
  choose S hS hd using dense_box
  have (p : ℕ) : Countable (S p) := (hS p).to_subtype
  let J := Σ p : ℕ, S p
  let T := fun a : J => a.2.val
  let A (N : ℕ) (a : J × ℕ) : ℂ := if inBox a.2 (T a.1) then
    kernelSmear W (m N) a.2 (T a.1) else 0
  obtain ⟨K,kp,c⟩ := pairKernel_control W bd
  let B := fun t : PairTest => (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + 1) * K
  have ba (a : J × ℕ) : ∀ᶠ N in atTop, ‖A N a‖ ≤ B (T a.1) := by
    by_cases h : inBox a.2 (T a.1)
    · filter_upwards [hm.tendsto_atTop.eventually (c _ _ h 1 one_pos)] with N hN
      simpa only [A, if_pos h] using hN
    · simp only [A,if_neg h,norm_zero,eventually_const]
      unfold B
      positivity
  obtain ⟨φ,hφ,b,hb⟩ := common_complex_subsequence A (fun a => ⟨_,ba a⟩)
  have ht := (hm.comp hφ).tendsto_atTop
  have dense (a : J) (p : ℕ) (h : inBox p (T a)) :
      Tendsto (fun N => kernelSmear W (m (φ N)) p (T a)) atTop (𝓝 (b (a,p))) :=
    (hb (a,p)).congr fun _ => if_pos h
  have existsRow (t : PairTest) (p : ℕ) : ∃ z : ℂ, inBox p t →
      Tendsto (fun n => kernelSmear W (m (φ n)) p t) atTop (𝓝 z) := by
    by_cases h : inBox p t
    · suffices ∃ z, Tendsto (fun n => kernelSmear W (m (φ n)) p t) atTop (𝓝 z) by
        exact this.imp fun _ v _ => v
      apply complex_limit_by_approximation
      intro ε he
      obtain ⟨δ,hδ,close⟩ := pairKernel_close W bd he
      obtain ⟨s,mem,ok,d⟩ := hd p t h δ hδ
      exact ⟨_,(dense ⟨p,s,mem⟩ p ok).cauchySeq,ht.eventually (close t s d p h ok)⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose row hrow using existsRow
  refine ⟨φ,hφ,row,hrow,fun p hp => ?_⟩
  have bb (a : J) (i : ℕ) : ‖b (a,p i)‖ ≤ B (T a) :=
    le_of_tendsto (hb (a,p i)).norm (hφ.tendsto_atTop.eventually (ba _))
  obtain ⟨q,hq,L,lim⟩ := common_complex_subsequence (fun i a => b (a,p i))
    (fun a => ⟨_,Eventually.of_forall (bb a)⟩)
  refine ⟨q,hq,fun t => ?_⟩
  apply complex_limit_by_approximation
  intro ε he
  obtain ⟨δ,hδ,close⟩ := pairKernel_close W bd he
  obtain ⟨p₀,h₀⟩ := (box_eventually t strictMono_id).exists
  obtain ⟨s,mem,_,d⟩ := hd p₀ t h₀ δ hδ
  let a : J := ⟨p₀,s,mem⟩
  refine ⟨_,(lim a).cauchySeq,?_⟩
  filter_upwards [box_eventually t (hp.comp hq),box_eventually s (hp.comp hq)] with j u v
  exact le_of_tendsto ((hrow t _ u).dist (dense a _ v)) (ht.eventually (close t s d _ u v))

theorem clock_limits (hg : g.IsSimple) (hs : 0 < slope) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ row : PairTest → ℕ → ℂ,
      (∀ t p, inBox p t →
        Tendsto (fun N => clockSmear g slope (m (φ N)) p t) atTop (𝓝 (row t p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ t, ∃ z, Tendsto (fun j => row t (p (q j))) atTop (𝓝 z) := by
  exact pairKernel_limits (clockKernel g slope) (critical_pair_bound hg hs) hm

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.clock_limits
