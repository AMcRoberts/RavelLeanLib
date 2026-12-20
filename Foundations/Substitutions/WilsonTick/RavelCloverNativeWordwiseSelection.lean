import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandOutcome

/-! # Independent amplitude cuts for every basis word on one common Wilson refinement -/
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

abbrev Letters (d : ℕ) := Fin d → Letter

def entry (g : GaugeGroup) (slope : ℝ) (a : Letters d) : Kernel g slope d :=
  fun N p => (family g slope).finiteMoment N p (basis ∘ a)

def clip (g : GaugeGroup) (slope : ℝ) (a : Letters d) (K : ℕ) : Kernel g slope d :=
  fun N p x => if ‖entry g slope a N p x‖ ≤ K then entry g slope a N p x else 0

def channel (g : GaugeGroup) (slope : ℝ) (i : Code) : Kernel g slope i.1 :=
  clip g slope i.2.1 i.2.2

theorem channel_bound (g : GaugeGroup) (slope : ℝ) (i : Code) : Bounded (channel g slope i) := by
  refine ⟨(i.2.2:ℝ)+1,by positivity,Eventually.of_forall fun N p x => ?_⟩
  unfold channel clip
  split
  · next h => exact h.trans (by linarith)
  · rw [norm_zero]; positivity

def Recorded (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (r : Rows) (H : Densities) :=
  ∀ d, ∀ a : Letters d, ∀ K, Density (clip g slope a K) m o
    (r ⟨d,a,K⟩) (H ⟨d,a,K⟩)

theorem record_all (hg : g.IsSimple) (hs : 0 < slope) (T : Family g slope) (W : Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ, ∃ row base : ℕ → Law, ∃ r : Rows,
      WilsonRegularity (refineWilsonMesh (family g slope) m hm) ∧ Mesh g slope m F ∧
      (∀ p, Tendsto (fun k => actual T (m k) p) atTop (𝓝 (base p))) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (K : Points 2 → ℂ) (G : ℝ → ℝ) (ρ : Measure ℝ) (ν P : Law) (H : Densities),
          TwoPoint g slope m (p ∘ q) hm F K G ρ ∧ Built T m (p ∘ q) row base ν P ∧
          Recorded g slope m (p ∘ q) r H ∧
          ∀ n b R, ∀ s : ℝ, 0 < s → s < 1 →
            WidthLoss g slope m (p ∘ q) n R s ∨ WidthLoss g slope m (p ∘ q) b R s ∨
              StableCuts g slope m (p ∘ q) n b R s W := by
  obtain ⟨m,hm,F,row,base,reg,mesh,physical,vol⟩ := History.construct hg hs T
  obtain ⟨j,hj,r,rmesh,rvol⟩ := select_kernels (fun i : Code => i.1)
    (channel g slope) (channel_bound g slope) hm
  obtain ⟨u',hu',archive,lim⟩ := catalogue_selection W (m ∘ j)
  let u := j ∘ u'
  have hu := hj.comp hu'
  have fine := History.submesh hg hs hm hu mesh
  refine ⟨m ∘ u,hm.comp hu,F,row,base,r,refineWilsonMesh_regular reg hu,fine,
    fun p => (physical p).comp hu.tendsto_atTop,fun p hp => ?_⟩
  obtain ⟨q,hq,K,G,ρ,ν,P,spec,law⟩ := vol p hp
  obtain ⟨l,hl,rv⟩ := rvol (p ∘ q) (hp.comp hq)
  obtain ⟨v',hv',z,last⟩ := volume_selection archive ((p ∘ q) ∘ l)
  let v := l ∘ v'
  have hv := hl.comp hv'
  have reps (i : Code) : ∃ H, Density (channel g slope i) (m ∘ u) (p ∘ q ∘ v) (r i) H := by
    choose z' lim' using rv i
    have mesh' (t : Probe i.1) (p : ℕ) (ht : inBox p t) :
        Tendsto (fun k => kernelSmear (channel g slope i) ((m ∘ u) k) p t) atTop (𝓝 (r i t p)) :=
      (rmesh i t p ht).comp hu'.tendsto_atTop
    have vol' (t : Probe i.1) :
        Tendsto (fun a => r i t ((p ∘ q ∘ v) a)) atTop (𝓝 (z' t)) :=
      (lim' t).comp hv'.tendsto_atTop
    obtain ⟨H,meas,limH⟩ := kernel_density _ (channel_bound g slope i)
      (hm.comp hu) (hp.comp (hq.comp hv)) (row := r i) mesh' vol'
    refine ⟨H,meas,fun t => ⟨(limH t).1,mesh' t,?_⟩⟩
    rw [← (limH t).2]
    exact vol' t
  choose H hH using reps
  have sp := History.refine_pair spec hu hv fine
  refine ⟨q ∘ v,hq.comp hv,K,G,ρ,ν,P,H,sp,refine_built hg hs law hu hv sp.axial,
    fun d a K => hH ⟨d,a,K⟩,?_⟩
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



end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
