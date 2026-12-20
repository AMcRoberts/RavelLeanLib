import Foundations.Substitutions.WilsonTick.RavelCloverNativeDenseLaw

/-! # One observation law for moving Wilson sums and sparse changes of separated tests -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


def StableCuts (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (n b R : ℕ) (s : ℝ) (W : Tables) :=
  (∀ i, MixedTables g slope m o n b R s W i → TestLimit m o W i) ∧
  (∀ d, ∀ t : WilsonFamily.SeparatedTest d, ∀ w : Coefficients g slope d,
      Sparse g slope m o n b R s (testWeights g slope t - w) →
      ∀ᶠ a in atTop, ∀ z : ℂ,
       Tendsto (fun k => (family g slope).smear (m k) (o a) (fun _ => Sum.inr 1) t)
         atTop (𝓝 z) ↔ Tendsto (fun k => response g slope w (m k) (o a)) atTop (𝓝 z)) ∧
  Subpower g slope m o n R s ∧ Subpower g slope m o b R s

theorem moving_law (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,reg,mesh,physical,vol⟩ := History.construct hg hs T
  obtain ⟨u,hu,archive,lim⟩ := catalogue_selection W m
  have fine := History.submesh hg hs hm hu mesh
  refine ⟨m ∘ u,hm.comp hu,F,row,base,refineWilsonMesh_regular reg hu,fine,
    fun p => (physical p).comp hu.tendsto_atTop,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,spec,law⟩ := vol p hp
  obtain ⟨v,hv,z,last⟩ := volume_selection archive (p ∘ q)
  have sp := History.refine_pair spec hu hv fine
  refine ⟨q ∘ v,hq.comp hv,K,G,ρ,ν,P,sp,refine_built hg hs law hu hv sp.axial,?_⟩
  intro n b R s pos sm
  by_cases x : WidthLoss g slope (m ∘ u) (p ∘ q ∘ v) n R s
  · exact .inl x
  by_cases y : WidthLoss g slope (m ∘ u) (p ∘ q ∘ v) b R s
  · exact .inr (.inl y)
  have left := (dense_or_primitive hg hs sp.axial pos sm n R).resolve_left x
  have right := (dense_or_primitive hg hs sp.axial pos sm b R).resolve_left y
  refine .inr (.inr ⟨?_,((smear_remainder hg hs sp.axial pos sm n b R).resolve_left x).resolve_left y,
    primitive_subpower hg hs sp.axial pos sm R left,
    primitive_subpower hg hs sp.axial pos sm R right⟩)
  intro i good
  exact (mixed_alternative hg hs sp.axial (W := W) (row := archive) (v := z) lim last pos sm good).resolve_right
    (fun h => h.elim x y)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.moving_law
