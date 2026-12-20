import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseSpine

/-! # One coefficient must carry the signed loss after the translation quotient -/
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

open History Recut

def Failure (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
    Whole g slope m o v t ∧ Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
    Candidate (promote ∘ v) t ∧ Visible g slope m o (promote ∘ v) t ∧
    OrbitLoss g slope m o (promote ∘ v) t

theorem wordwise_construction (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law, ∃ r : Rows,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law) (H : Densities) (D : Answers),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          Recorded g slope m (p ∘ q) r H ∧
          Recovering g slope m (p ∘ q) D ∧
          ((refineWilsonMesh (family g slope) m hm).Converges (p ∘ q) (fun v => extend D v) ∨
            Failure g slope m (p ∘ q)) ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,phys,vol⟩ := record_all hg hs T W
  refine ⟨m,hm,F,row,base,r,reg,mesh,phys,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,sp,built,recorded,cuts⟩ := vol p hp
  choose D hD using fun n (v : Letters n) => density (hp.comp hq) recorded v
  have recov : Recovering g slope m (p ∘ q) D := hD
  refine ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,?_,cuts⟩
  rcases word_alternative hg hs hm (hp.comp hq) recov with ok|⟨n,pos,v,t,noise,rest⟩
  · exact .inl ok
  exact .inr ⟨n,pos,v,t,whole_loss hs noise,rest⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.wordwise_construction
