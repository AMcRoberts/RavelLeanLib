import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseCoverage

/-! # A full-tail obstruction has a measured price on every physical cut -/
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

open Recut
open CloverSplit (nested)
variable {n : ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

def Demand (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1)) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∃ᶠ K in atTop, ∃ᶠ j in atTop,
        ε < ‖quotientTail g slope v t 1 K (m j) p‖) ∨
     (∃ᶠ K in atTop, ∃ u : Points (n+1) → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
       (∃ᶠ l in atTop, ∃ᶠ j in atTop, ε < ‖quotientTail g slope v t u K (m j) (o l)‖) ∧
       ((∀ i, promote (v i) = none) → ∀ s : ℝ, 0 < s → s < 1 → ∀ b c R,
         WidthLoss g slope m o b R s ∨ WidthLoss g slope m o c R s ∨
         ∀ k : ℕ, 0 < k → ∃ᶠ l in atTop, ∃ᶠ j in atTop,
           let N := m j; let p := o l
           ε < ‖quotientTail g slope v t u K N p‖ ∧
           (ε/2 < ‖exterior g slope b c R s v t u K N p‖ ∨
            (ε/2)^k < footprint g slope v t u K N p ^ k * ((N:ℝ)+2)))))

theorem demand (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {v : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}
    (h : Whole g slope m o v t) : Demand g slope m o v t := by
  obtain ⟨ε,ep,h⟩ := h
  refine ⟨ε,ep,h.imp_right ?_⟩
  intro high
  apply high.mono
  rintro K ⟨u,cu,hu,big⟩
  refine ⟨u,cu,hu,big,fun native s sp sm b c R => ?_⟩
  rcases coverage_power hg hs L sp sm v native b c R with bad|bad|ok
  · exact .inl bad
  · exact .inr (.inl bad)
  refine .inr (.inr fun k kp => ?_)
  have ev := ok k kp
  rw [eventually_curry_iff] at ev
  apply big.mp
  filter_upwards [ev] with l good many
  apply many.mp
  filter_upwards [good] with j bound high
  let A := quotientTail g slope v t u K (m j) (o l)
  let E := exterior g slope b c R s v t u K (m j) (o l)
  change ε < ‖A‖ at high
  refine ⟨high,or_iff_not_imp_left.mpr fun small => ?_⟩
  change ¬ ε/2 < ‖E‖ at small
  have gap : ε/2 < ‖A-E‖ := by
    linarith only [high,not_lt.mp small,norm_le_norm_add_norm_sub' A E]
  exact (pow_lt_pow_left₀ gap (half_pos ep).le kp.ne').trans_le (bound t u K)

def PricedFailure (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
    Demand g slope m o v t ∧ Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
    Candidate (promote ∘ v) t ∧ Visible g slope m o (promote ∘ v) t ∧
    OrbitLoss g slope m o (promote ∘ v) t

open History

theorem ordered_construction (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law, ∃ r : Rows,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law) (H : Densities) (D : Answers),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          Recorded g slope m (p ∘ q) r H ∧
          Recovering g slope m (p ∘ q) D ∧
          ((refineWilsonMesh (family g slope) m hm).Converges (p ∘ q) (fun v => extend D v) ∨
            PricedFailure g slope m (p ∘ q)) ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,phys,vol⟩ := wordwise_construction hg hs T W
  refine ⟨m,hm,F,row,base,r,reg,mesh,phys,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,out,cuts⟩ := vol p hp
  refine ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,out.imp_right ?_,cuts⟩
  rintro ⟨n,pos,v,t,whole,rest⟩
  exact ⟨n,pos,v,t,demand hg hs sp.axial whole,rest⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.ordered_construction
