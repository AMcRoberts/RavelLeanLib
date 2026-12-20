import Foundations.Substitutions.WilsonTick.RavelBalanceLoss

/-! # Collapse of the ratio erases the entire balanced pair, including at equal times -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m : ℕ → ℕ} {p : ℕ}

theorem balanced_kernel_zero (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (loss : Tendsto (fun i => pairRatio g slope (m i)) atTop (𝓝 0))
    (t : PairTest) (hp : inBox p t) :
    Tendsto (fun i => kernelSmear (boxPair g slope (balancedZ g slope)) (m i) p t)
      atTop (𝓝 0) := by
  obtain ⟨K,_,pay⟩ := pairKernel_control _ (balancedPair_bound g slope)
  obtain ⟨B,_,base⟩ := clock_control hg hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have inv : Tendsto (fun k : ℕ => ((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have small := ((damp_limit hp).add inv).mul_const K
  rw [add_zero,zero_mul] at small
  obtain ⟨k,hk⟩ := (small.eventually (gt_mem_nhds (half_pos he))).exists
  have a := pay _ _ (damp_box hp k).1 (((k:ℝ)+1)⁻¹) (by positivity)
  have b := base _ _ (damp_box hp k).2 1 one_pos
  let J := (‖∫ x, ((‖outgoingPair t p k x‖ : ℝ) : ℂ)‖ + 1) * B
  have v := loss.mul_const J
  rw [zero_mul] at v
  filter_upwards [hm.tendsto_atTop.eventually a,hm.tendsto_atTop.eventually b,
    v.eventually (gt_mem_nhds (half_pos he))] with i h1 h2 h3
  rw [dist_zero_right,damp_identity g slope (m i) p k t]
  apply (norm_add_le _ _).trans_lt
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ratio_range _ _ _).1.le]
  exact (add_lt_add (h1.trans_lt hk)
    ((mul_le_mul_of_nonneg_left h2 (ratio_range g slope (m i)).1.le).trans_lt h3)).trans_eq
    (add_halves _)

theorem balanced_smear_zero (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (loss : Tendsto (fun i => pairRatio g slope (m i)) atTop (𝓝 0))
    (t : WilsonFamily.SeparatedTest 2) (hp : (balancedFamily g slope).suitable p t) :
    Tendsto (fun i => (balancedFamily g slope).smear (m i) p traceLabels t) atTop (𝓝 0) := by
  have a : (criticalFamily g slope).suitable p t := hp
  have b : inBox p (weightedTest t a) :=
    divided_box t _ (Complex.continuous_ofReal.comp (boxWeight_cont p)) (boxWeight_ne a) a
  exact (balanced_kernel_zero hg hs hm loss _ b).congr
    fun i => weightedTest_exact (m i) (balancedZ g slope) t a

theorem full_pair_alternative (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ a ∈ Icc (0:ℝ) 1,
      Tendsto (fun i => pairRatio g slope (m i)) atTop (𝓝 a) ∧
      WilsonRegularity (refineWilsonMesh (balancedFamily g slope) m hm) ∧
      (∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ G, FullTracePair g slope (balancedZ g slope) m hm (p ∘ q) G ∧
          (0 < a → FullTracePair g slope (traceNormalization g slope) m hm (p ∘ q)
            (fun x => G x / a))) ∧
      (a = 0 → ∀ p t, (balancedFamily g slope).suitable p t →
        Tendsto (fun i => (balancedFamily g slope).smear (m i) p traceLabels t)
          atTop (𝓝 0)) := by
  obtain ⟨a,ha,n,hn,h⟩ := ratio_subsequence g slope
  obtain ⟨φ,hφ,reg,vol⟩ := full_pair_limits g hs hn
  have lim := h.comp hφ.tendsto_atTop
  refine ⟨n ∘ φ,hn.comp hφ,a,ha,lim,reg,fun p hp => ?_,?_⟩
  · obtain ⟨q,hq,G,L⟩ := vol p hp
    exact ⟨q,hq,G,L,fun pos => L.recover pos lim⟩
  · rintro rfl p t ht
    exact balanced_smear_zero hg hs (hn.comp hφ) lim t ht

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.balanced_smear_zero
#print axioms Foundations.Substitutions.WilsonTick.full_pair_alternative
