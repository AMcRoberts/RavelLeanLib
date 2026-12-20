import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthLimit

/-! # One ordered refinement for all realized two-time smears and the Wilson history -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


theorem width_law (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          ∀ i n b R, ∀ s : ℝ, 0 < s → s < 1 →
            RealizedTable g slope m (p ∘ q) n b R s W i →
            TestLimit m (p ∘ q) W i ∨ FixedBlocks g slope m (p ∘ q) n R s ∨
              FixedBlocks g slope m (p ∘ q) b R s := by
  obtain ⟨m,hm,F,row,base,reg,mesh,physical,vol⟩ := History.construct hg hs T
  obtain ⟨u,hu,archive,lim⟩ := catalogue_selection W m
  have fine := History.submesh hg hs hm hu mesh
  refine ⟨m ∘ u,hm.comp hu,F,row,base,refineWilsonMesh_regular reg hu,fine,
    fun p => (physical p).comp hu.tendsto_atTop,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,spec,law⟩ := vol p hp
  obtain ⟨v,hv,z,last⟩ := volume_selection archive (p ∘ q)
  have sp := History.refine_pair spec hu hv fine
  refine ⟨q ∘ v,hq.comp hv,K,G,ρ,ν,P,sp,refine_built hg hs law hu hv sp.axial,?_⟩
  intro i n b R s pos sm good
  exact test_alternative hg hs sp.axial (W := W) (row := archive) (v := z) lim last pos sm good

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.width_law
