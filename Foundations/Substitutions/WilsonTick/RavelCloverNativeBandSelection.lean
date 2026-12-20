import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandDensity

/-! # A single ordered refinement for countably many kernels of varying arity -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

private def pairL1 (t : (Probe d)) : Points d →₁[volume] ℂ :=
  (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).toL1 t

private theorem pairL1_dist (s t : (Probe d)) :
    dist (pairL1 s) (pairL1 t) = ‖∫ x, ((‖(s-t) x‖ : ℝ) : ℂ)‖ := by
  have hi : Integrable (fun x => s x - t x) volume :=
    (s.continuous.sub t.continuous).integrable_of_hasCompactSupport
      (s.hasCompactSupport.sub t.hasCompactSupport)
  rw [dist_eq_norm, integral_complex_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
  change ‖hi.toL1 _‖ = ∫ x, ‖s x - t x‖
  rw [Integrable.norm_toL1_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]

private theorem dense_box (p : ℕ) :
    ∃ S : Set ((Probe d)), S.Countable ∧
      ∀ t : (Probe d), inBox p t → ∀ δ : ℝ, 0 < δ →
        ∃ s ∈ S, inBox p s ∧ dist (pairL1 t) (pairL1 s) < δ := by
  classical
  let T := {t : (Probe d) // inBox p t}
  let f (t : T) := pairL1 t.val
  have : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : MeasurableSpace.CountablyGenerated (Points d) := BorelSpace.countablyGenerated
  have : SigmaFinite (volume : Measure (Points d)) := by infer_instance
  have : MeasureTheory.IsSeparable (volume : Measure (Points d)) :=
    isSeparable_of_sigmaFinite _
  have : SecondCountableTopology (Points d →₁[volume] ℂ) := Lp.SecondCountableTopology
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Set.range f)
  choose pick hpick using fun y : Set.range f => y.property
  refine ⟨(fun y => (pick y).val) '' D, hD.image _, fun t ht δ hδ => ?_⟩
  obtain ⟨y,hyδ,hy⟩ := Metric.dense_iff.mp hd ⟨f ⟨t,ht⟩,Set.mem_range_self _⟩ δ hδ
  refine ⟨(pick y).val, ⟨y,hy,rfl⟩,(pick y).property,?_⟩
  change dist (f ⟨t,ht⟩) (f (pick y)) < δ
  rw [hpick]
  exact (dist_comm _ _).trans_lt (Metric.mem_ball.mp hyδ)


variable (W : Kernel g slope d)

private theorem kernel_close (bd : Bounded W) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ t s : (Probe d), dist (pairL1 t) (pairL1 s) < δ →
      ∀ p, inBox p t → inBox p s →
        ∀ᶠ N in atTop, dist (kernelSmear W N p t) (kernelSmear W N p s) ≤ ε := by
  obtain ⟨K,hK,bound⟩ := kernel_control W bd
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


theorem select_kernels {ι : Type} [Countable ι] (arity : ι → ℕ)
    (V : ∀ i, Kernel g slope (arity i)) (bounded : ∀ i, Bounded (V i))
    {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ row : ∀ i, Probe (arity i) → ℕ → ℂ,
      (∀ i t p, inBox p t →
        Tendsto (fun N => kernelSmear (V i) (m (φ N)) p t) atTop (𝓝 (row i t p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∀ i t, ∃ z, Tendsto (fun j => row i t (p (q j))) atTop (𝓝 z) := by
  classical
  choose S hS hd using fun i => dense_box (d := arity i)
  have (i : ι) (p : ℕ) : Countable (S i p) := (hS i p).to_subtype
  let J := Σ i : ι, Σ p : ℕ, ↥(S i p)
  let T := fun a : J => a.2.2.val
  let A (N : ℕ) (a : J × ℕ) : ℂ := if inBox a.2 (T a.1) then
    kernelSmear (V a.1.1) (m N) a.2 (T a.1) else 0
  choose K kp c using fun i => kernel_control (V i) (bounded i)
  let B := fun (i : ι) (t : Probe (arity i)) => (‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖ + 1) * K i
  have ba (a : J × ℕ) : ∀ᶠ N in atTop, ‖A N a‖ ≤ B a.1.1 (T a.1) := by
    by_cases h : inBox a.2 (T a.1)
    · filter_upwards [hm.tendsto_atTop.eventually (c _ _ _ h 1 one_pos)] with N hN
      simpa only [A, if_pos h] using hN
    · simp only [A,if_neg h,norm_zero,eventually_const]
      unfold B
      have := kp a.1.1
      positivity
  obtain ⟨φ,hφ,b,hb⟩ := common_complex_subsequence A (fun a => ⟨_,ba a⟩)
  have ht := (hm.comp hφ).tendsto_atTop
  have dense (a : J) (p : ℕ) (h : inBox p (T a)) :
      Tendsto (fun N => kernelSmear (V a.1) (m (φ N)) p (T a)) atTop (𝓝 (b (a,p))) :=
    (hb (a,p)).congr fun _ => if_pos h
  have existsRow (i : ι) (t : Probe (arity i)) (p : ℕ) : ∃ z : ℂ, inBox p t →
      Tendsto (fun n => kernelSmear (V i) (m (φ n)) p t) atTop (𝓝 z) := by
    by_cases h : inBox p t
    · suffices ∃ z, Tendsto (fun n => kernelSmear (V i) (m (φ n)) p t) atTop (𝓝 z) by
        exact this.imp fun _ v _ => v
      apply complex_limit_by_approximation
      intro ε he
      obtain ⟨δ,hδ,close⟩ := kernel_close (V i) (bounded i) he
      obtain ⟨s,mem,ok,d⟩ := hd i p t h δ hδ
      exact ⟨_,(dense ⟨i,p,s,mem⟩ p ok).cauchySeq,ht.eventually (close t s d p h ok)⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose row hrow using existsRow
  refine ⟨φ,hφ,row,hrow,fun p hp => ?_⟩
  have bb (a : J) (i : ℕ) : ‖b (a,p i)‖ ≤ B a.1 (T a) :=
    le_of_tendsto (hb (a,p i)).norm (hφ.tendsto_atTop.eventually (ba _))
  obtain ⟨q,hq,L,lim⟩ := common_complex_subsequence (fun i a => b (a,p i))
    (fun a => ⟨_,Eventually.of_forall (bb a)⟩)
  refine ⟨q,hq,fun i t => ?_⟩
  apply complex_limit_by_approximation
  intro ε he
  obtain ⟨δ,hδ,close⟩ := kernel_close (V i) (bounded i) he
  obtain ⟨p₀,h₀⟩ := (box_eventually t strictMono_id).exists
  obtain ⟨s,mem,_,d⟩ := hd i p₀ t h₀ δ hδ
  let a : J := ⟨i,p₀,s,mem⟩
  refine ⟨_,(lim a).cauchySeq,?_⟩
  filter_upwards [box_eventually t (hp.comp hq),box_eventually s (hp.comp hq)] with j u v
  exact le_of_tendsto ((hrow i t _ u).dist (dense a _ v)) (ht.eventually (close t s d _ u v))

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
