import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryNormalized

/-! # Existence of a common Wilson observation history and its physical probability -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace History
open CloverSplit (nested)

structure Built (T : Family g slope) (m o : ℕ → ℕ) (row base : ℕ → Law) (ν P : Law) : Prop where
  recorded : Ordered (wilson (source T)) m o row ν
  original : Ordered (actual T) m o base P
  weight : ∀ f : C(Cube,ℝ), (∫ x, f x ∂(P : Measure Cube)) =
    ∫ x, vacuum x * f x ∂(ν : Measure Cube)
  finite : ∀ k, Tendsto (fun a : ℕ × ℕ => marginal (actual T (m a.2) (o a.1)) k)
    nested (𝓝 (marginal P k))
  compatible : ∀ k l (h : k ≤ l),
    (marginal P l).map (forget_cont h).measurable.aemeasurable = marginal P k
  normalized : ∀ i j, Tendsto (fun a : ℕ × ℕ => normWord T (m a.2) (o a.1) i j)
    nested (𝓝 ((∫ x, unitRead (i+1) x * unitRead (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ))
  singles : ∀ i, (T i).arity = 1 → 0 < slack ν (i+1)
  recoverable : ∀ i j, 0 < slack ν (i+1) → 0 < slack ν (j+1) →
    Tendsto (fun a : ℕ × ℕ => readWord T (m a.2) (o a.1) i j)
      nested (𝓝 ((∫ x, readout ν (i+1) x * readout ν (j+1) x ∂(ν : Measure Cube) : ℝ) : ℂ))
  alternative : ∀ i, 0 < slack ν (i+1) ∨
    (slack ν (i+1) = 0 ∧ Tendsto (fun a : ℕ × ℕ => (readWord T (m a.2) (o a.1) i i).re)
      nested atTop)
  split : ∀ i j, decode ν i j =
    (∫ x, ratio ν i x * ratio ν j x ∂(P : Measure Cube)) + boundary ν i j

theorem construct (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P := by
  obtain ⟨m,hm,F,row,reg,mesh,h,vol⟩ := joint_law hg hs (source T)
  let base := fun p => physical (row p) (row_mass (T := T) hm h p)
  refine ⟨m,hm,F,row,base,reg,mesh,fun p => ?_,fun p hp => ?_⟩
  · apply physical_limit (h p)
    filter_upwards [hm.tendsto_atTop.eventually_gt_atTop 0] with k hk f
    exact actual_integral T hk p f
  obtain ⟨q,hq,K,G,ρ,ν,spec,v⟩ := vol p hp
  let u := unit_mass (T := T) hm v
  have phys := actual_ordered (T := T) hm v
  have L := spec.axial
  refine ⟨q,hq,K,G,ρ,ν,physical ν u,spec,v,phys,physical_integral ν u,phys.marginals,
    fun _ _ h => consistency _ h,?_,?_,?_,?_,boundary_formula ν u⟩
  · exact fun i j => all_normal hg hs L (T := withVacuum T) v (i+1) (j+1)
  · exact fun i hi => (single_margin hg hs L (T := withVacuum T) v (i := i+1) hi).1
  · exact fun i j hi hj => finite_correlations hg hs L (T := withVacuum T) v
      (i := i+1) (j := j+1) hi hj
  · intro i
    rcases diagonal hg hs L (T := withVacuum T) v (i+1) with ⟨a,_⟩|b
    · exact .inl a
    exact .inr b

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.History.construct
