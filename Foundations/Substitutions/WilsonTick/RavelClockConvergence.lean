import Foundations.Substitutions.WilsonTick.RavelTimeFactor

/-! # Convergence of the original smeared critical Wilson pair -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def TimePairConverges (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (hm : StrictMono m)
    (order : ℕ → ℕ) (G : Points 2 → ℂ) : Prop :=
  let C := refineWilsonMesh (criticalFamily g slope) m hm
  AEStronglyMeasurable G volume ∧
    ∀ t : WilsonFamily.SeparatedTest 2, HasClockFactor t →
      Integrable (fun x => t x * G x) volume ∧
      (∀ᶠ j in atTop, C.suitable (order j) t) ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p traceLabels t) atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (order j)) atTop (𝓝 (∫ x, t x * G x))

theorem clock_to_pair (hg : g.IsSimple) (hs : 0 < slope)
    {φ o : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono o)
    {row : PairTest → ℕ → ℂ} {z : PairTest → ℂ}
    (mesh : ∀ t p, inBox p t →
      Tendsto (fun N => clockSmear g slope (φ N) p t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (o j)) atTop (𝓝 (z t))) :
    ∃ G, TimePairConverges g slope φ hφ o G := by
  classical
  let C := criticalFamily g slope
  obtain ⟨H,hm,h⟩ := clock_density hg hs hφ ho mesh vol
  let G := fun x => H x / openClock x
  refine ⟨G,(hm.aemeasurable.div openClock_cont.measurable.aemeasurable).aestronglyMeasurable,
    fun t ht => ?_⟩
  obtain ⟨f,sub,eq⟩ := ht
  have same : (fun x => t x * G x) =ᵐ[volume] fun x => f x * H x := by
    filter_upwards [openClock_nonzero_ae] with x hx
    unfold G
    rw [eq x,mul_assoc,mul_div_cancel₀ _ hx]
  have ok : ∀ᶠ j in atTop, C.suitable (o j) t :=
    (ravel_converges (g := g) hs o ho 2 (fun _ => ⟨(0,1),by decide⟩) t).1
  have box (p : ℕ) (hp : C.suitable p t) : inBox p f := by
    intro x hx i d
    have e := hp (sub hx) i d
    have u : ((C.period p).val:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rwa [u] at e
  let r := fun p => if hp : C.suitable p t then row (seamTest f (box p hp)) p else 0
  refine ⟨(h f).1.congr same.symm,ok,r,?_,?_⟩
  · intro p hp
    have hp' : C.suitable p t := hp
    rw [show r p = _ from dif_pos hp']
    refine (mesh _ p (seam_box (box p hp'))).congr fun n => ?_
    change clockSmear g slope (φ n) p _ = C.smear (φ n) p traceLabels t
    unfold clockSmear kernelSmear clockKernel WilsonFamily.smear
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    let y := pairPlace C (φ n) p x
    change seamTest f (box p hp') y * (clockWeight p y * _) = t y * _
    rw [← mul_assoc,seam_cancels,eq]
  · rw [integral_congr_ae same,← (h f).2]
    refine (vol f).congr' ?_
    filter_upwards [ok,seam_eventually_one f ho] with i good e
    unfold r
    rw [dif_pos good,e (box _ good)]

theorem critical_pair_limits (hg : g.IsSimple) (hs : 0 < slope)
    {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      WilsonRegularity (refineWilsonMesh (criticalFamily g slope) (m ∘ φ) (hm.comp hφ)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ G, TimePairConverges g slope (m ∘ φ) (hm.comp hφ) (p ∘ q) G := by
  obtain ⟨φ,hφ,row,mesh,vol⟩ := clock_limits hg hs hm
  refine ⟨φ,hφ,refineWilsonMesh_regular (ravelTraceWilsonFamily_regular hs _) (hm.comp hφ),
    fun p hp => ?_⟩
  obtain ⟨q,hq,v⟩ := vol p hp
  choose z lim using v
  exact ⟨q,hq,clock_to_pair hg hs (hm.comp hφ) (hp.comp hq)
    (row := row) (z := z) mesh lim⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.critical_pair_limits
