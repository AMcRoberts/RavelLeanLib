import Foundations.Substitutions.WilsonTick.RavelCloverNativeMobileEndpoint

/-! # Local Wilson reconstruction with mobile cuts and fixed-volume boundary payment -/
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

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {i : Fin d} {v : Letters d} {t : WilsonFamily.SeparatedTest d}


open History Recut

def MobileAdmitted (g : GaugeGroup) (slope : ℝ) (o : ℕ → ℕ)
    (w : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :=
  ∀ a, weight w a ≠ 0 →
    (∃ f : Fin d → Directions, a = plaq ∘ f) ∨
      ∃ i, SingleScale (promote ∘ a) i ∧
        (ArcCover g slope o i t ∨ CoveredBoxes g slope (promote ∘ a) i t)

theorem mobile_limit (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) {D : Answers} (h : Recovering g slope m o D)
    (w : Fin d → Token) (t : WilsonFamily.SeparatedTest d) (ok : MobileAdmitted g slope o w t) :
    ReadLimit g slope m o w (extend D w) t := by
  apply extend_read hs ho h
  intro a nonzero
  apply tight_quiet
  rcases ok a nonzero with ⟨f,rfl⟩|⟨j,single,old|new⟩
  · exact plaq_only g slope hm f t
  · exact tight_mono hm (compression hg hs a) (arc_tight hg hs hm single old)
  exact finite_tight hg hs hm ho single new

def MobileFailure (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
    Pinned g slope m o v t ∧
    Demand g slope m o v t ∧ Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
    Candidate (promote ∘ v) t ∧ Visible g slope m o (promote ∘ v) t ∧
    OrbitLoss g slope m o (promote ∘ v) t ∧
    (∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)) ∧
    ∀ i, SingleScale (promote ∘ v) i → ¬ ArcCover g slope o i t ∧
      ¬ CoveredBoxes g slope (promote ∘ v) i t ∧
      (EndSupport i t → WideWitness g slope m i v t)

theorem mobile_construction (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law, ∃ r : Rows,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law) (H : Densities) (D : Answers),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          Recorded g slope m (p ∘ q) r H ∧
          Recovering g slope m (p ∘ q) D ∧
          (∀ v : Fin 2 → Token, ∀ t : WilsonFamily.SeparatedTest 2,
            NoSlice v ∨ apartTime t ∨ Eighth t → ReadLimit g slope m (p ∘ q) v (extend D v) t) ∧
          (∀ d, ∀ w : Fin d → Token, ∀ t : WilsonFamily.SeparatedTest d,
            MobileAdmitted g slope (p ∘ q) w t → ReadLimit g slope m (p ∘ q) w (extend D w) t) ∧
          ((refineWilsonMesh (family g slope) m hm).Converges (p ∘ q) (fun v => extend D v) ∨
            MobileFailure g slope m (p ∘ q)) ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,phys,vol⟩ := spectator_construction hg hs T W
  refine ⟨m,hm,F,row,base,r,reg,mesh,phys,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,pairLaw,_,out,cuts⟩ := vol p hp
  refine ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,pairLaw,
    fun _ => mobile_limit hg hs hm (hp.comp hq) recov,out.imp_right ?_,cuts⟩
  rintro ⟨n,pos,v,t,whole,vis,orb,can,pr,porb,contact,old⟩
  have bad := (lose_iff hm (Nat.succ_pos n)).mpr vis
  refine ⟨n,pos,v,t,pin_loss hg hs hm (hp.comp hq) bad,whole,vis,orb,can,pr,porb,contact,?_⟩
  intro j single
  exact ⟨(old j single).1,fun cover => bad (finite_tight hg hs hm (hp.comp hq) single cover),
    at_endpoint hg hs hm (hp.comp hq) bad single⟩

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.mobile_construction
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.mobile_cost
