import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandBridge

/-! # Simultaneous uncut Wilson reconstruction and its lattice alternatives -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


open History Recut

theorem wilson_construction (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law, ∃ r : Rows,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law) (H : Densities) (D : Functions),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          Resolved g slope m (p ∘ q) r H ∧
          Converging g slope m (p ∘ q) H D ∧
          ((refineWilsonMesh (family g slope) m hm).Converges (p ∘ q) (fun {n} v => D n v) ∨
            ∃ n, ∃ v : Fin n → Token, ∃ t : WilsonFamily.SeparatedTest n,
              Obstruction g slope m (p ∘ q) v t) ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,phys,vol⟩ := construct_bands hg hs T W
  refine ⟨m,hm,F,row,base,r,reg,mesh,phys,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,sp,built,resolve,cuts⟩ := vol p hp
  choose D hD using fun n (v : Fin n → Token) => shared_density hs (hp.comp hq) resolve v
  exact ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,resolve,hD,wilson_or_obstruction hm
    (show Converging g slope m (p ∘ q) H D from hD),cuts⟩

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.wilson_construction
