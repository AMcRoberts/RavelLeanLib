import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedCover

/-! # The residual two-point alternative on the common all-order construction -/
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


open Recut History

theorem jet_support (t : WilsonFamily.SeparatedTest 2) (k : ℕ) :
    tsupport (jet t k) ⊆ tsupport t := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [jet]
    exact (tsupport_fderiv_apply_subset ℝ direction).trans ih

def Contact (v : Letters 2) (t : WilsonFamily.SeparatedTest 2) :=
  (∃ i, v i = traceLetter) ∧
  ∃ x ∈ tsupport t, x 1 timeAxis = x 0 timeAxis ∧ x 1 ≠ x 0 ∧
    ∃ k : ℕ, k < 8 ∧ jet t k x ≠ 0

theorem contact_needed (hg : g.IsSimple) (hs : 0 < slope)
    (hm : StrictMono m) (ho : StrictMono o) {v : Letters 2} {t : WilsonFamily.SeparatedTest 2}
    (visible : Visible g slope m o v t) : Contact v t := by
  have bad := (lose_iff hm (by decide : 0 < 2)).mpr visible
  constructor
  · by_contra! none
    apply bad
    apply axis_tight hg hs hm ho
    intro i
    have hi := none i
    generalize v i = z at hi ⊢
    rcases z with _|(_|(_|u))
    · decide
    · decide
    · exact (hi rfl).elim
    · simp [promote,traceLetter]
  have fail : ¬ FlatJet t := fun flat => bad (eighth_tight hg hs hm ho v t (flat_eighth flat))
  unfold FlatJet at fail
  push Not at fail
  obtain ⟨x,eq,k,lt,nz⟩ := fail
  have mem := jet_support t k (subset_tsupport _ nz)
  have inj : Function.Injective x.ofLp := t.tsupport_subset mem
  exact ⟨x,mem,eq,inj.ne (by decide : (1 : Fin 2) ≠ 0),k,lt,nz⟩

def MixedFailure (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ v : Letters (n+1), ∃ t : WilsonFamily.SeparatedTest (n+1),
    Demand g slope m o v t ∧ Visible g slope m o v t ∧ OrbitLoss g slope m o v t ∧
    Candidate (promote ∘ v) t ∧ Visible g slope m o (promote ∘ v) t ∧
    OrbitLoss g slope m o (promote ∘ v) t ∧
    ∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)

theorem mixed_construction (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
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
          ((refineWilsonMesh (family g slope) m hm).Converges (p ∘ q) (fun v => extend D v) ∨
            MixedFailure g slope m (p ∘ q)) ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,r,reg,mesh,phys,vol⟩ := ordered_construction hg hs T W
  refine ⟨m,hm,F,row,base,r,reg,mesh,phys,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,out,cuts⟩ := vol p hp
  refine ⟨q,hq,K,G,ρ,ν,P,H,D,sp,built,recorded,recov,
    all_separated hg hs hm (hp.comp hq) recov,out.imp_right ?_,cuts⟩
  rintro ⟨n,pos,v,t,whole,vis,orb,can,pr,porb⟩
  refine ⟨n,pos,v,t,whole,vis,orb,can,pr,porb,?_⟩
  intro e
  have h : n = 1 := by omega
  subst n
  exact contact_needed hg hs hm (hp.comp hq) vis

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Bands.Wordwise.mixed_construction
