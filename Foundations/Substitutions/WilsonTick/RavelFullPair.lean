import Foundations.Substitutions.WilsonTick.RavelTraceBalance

/-! # All separated tests of the balanced trace pair

One normalization and one mesh schedule precede all volume orders.
No condition on the behavior of a test at equal times is used.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def FullTracePair (g : GaugeGroup) (slope : ℝ) (Z : ℕ → ℝ) (m : ℕ → ℕ) (hm : StrictMono m)
    (order : ℕ → ℕ) (G : Points 2 → ℂ) : Prop :=
  let C := refineWilsonMesh (ravelTraceWilsonFamily g slope Z) m hm
  AEStronglyMeasurable G volume ∧
    ∀ t : WilsonFamily.SeparatedTest 2,
      Integrable (fun x => t x * G x) volume ∧
      (∀ᶠ j in atTop, C.suitable (order j) t) ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p traceLabels t) atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (order j)) atTop (𝓝 (∫ x, t x * G x))

def weightedTest (t : WilsonFamily.SeparatedTest 2) {p : ℕ}
    (hp : (criticalFamily g slope).suitable p t) : PairTest :=
  dividedTest t _ (Complex.continuous_ofReal.comp (boxWeight_cont p)) (boxWeight_ne hp)

def freeTest (t : WilsonFamily.SeparatedTest 2) : PairTest :=
  dividedTest t _ (Complex.continuous_ofReal.comp spaceWeight_cont) (spaceWeight_ne t)

theorem weightedTest_exact {p : ℕ} (N : ℕ) (Z : ℕ → ℝ) (t : WilsonFamily.SeparatedTest 2)
    (hp : (criticalFamily g slope).suitable p t) :
    kernelSmear (boxPair g slope Z) N p (weightedTest t hp) =
    (ravelTraceWilsonFamily g slope Z).smear N p traceLabels t := by
  unfold kernelSmear WilsonFamily.smear boxPair
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := pairPlace (criticalFamily g slope) N p x
  let V := (ravelTraceWilsonFamily g slope Z).finiteMoment N p traceLabels x
  change t y / (boxWeight p y : ℂ) * ((boxWeight p y : ℂ) * V) = t y * V
  by_cases h : y ∈ tsupport t
  · rw [← mul_assoc,div_mul_cancel₀ _ (boxWeight_ne hp _ h)]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_div,zero_mul,zero_mul]

theorem full_pair_of_kernel (hs : 0 < slope) {Z : ℕ → ℝ}
    (bd : PairBound (boxPair g slope Z)) {φ o : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono o)
    {row : PairTest → ℕ → ℂ} {z : PairTest → ℂ}
    (mesh : ∀ t p, inBox p t →
      Tendsto (fun N => kernelSmear (boxPair g slope Z) (φ N) p t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (o j)) atTop (𝓝 (z t))) :
    ∃ G, FullTracePair g slope Z φ hφ o G := by
  classical
  let C := criticalFamily g slope
  obtain ⟨H,hm,h⟩ := pairKernel_density _ bd hφ ho mesh vol
  let G := fun x => H x / (spaceWeight x : ℂ)
  refine ⟨G,(hm.aemeasurable.div
    (Complex.continuous_ofReal.comp spaceWeight_cont).measurable.aemeasurable).aestronglyMeasurable,
    fun t => ?_⟩
  have eq : (fun x => t x * G x) = (fun x => freeTest t x * H x) := by
    funext x
    change t x * (H x / (spaceWeight x : ℂ)) = t x / (spaceWeight x : ℂ) * H x
    ring
  have ok : ∀ᶠ j in atTop, C.suitable (o j) t :=
    (ravel_converges (g := g) hs o ho 2 (fun _ => ⟨(0,1),by decide⟩) t).1
  let r := fun p => if hp : C.suitable p t then row (weightedTest t hp) p else 0
  refine ⟨eq.symm ▸ (h _).1,ok,r,?_,?_⟩
  · intro p hp
    have h' : C.suitable p t := hp
    rw [show r p = _ from dif_pos h']
    have b : inBox p (weightedTest t h') :=
      divided_box t _ (Complex.continuous_ofReal.comp (boxWeight_cont p)) (boxWeight_ne h') h'
    exact (mesh _ p b).congr fun n => weightedTest_exact (φ n) Z t h'
  · rw [eq,← (h _).2]
    refine (vol _).congr' ?_
    filter_upwards [ok,boxWeight_stable t ho] with j hp same
    have e : weightedTest t hp = freeTest t := by
      ext x
      change t x / (boxWeight (o j) x : ℂ) = t x / (spaceWeight x : ℂ)
      by_cases a : x ∈ tsupport t
      · rw [same x a]
      · rw [image_eq_zero_of_notMem_tsupport a,zero_div,zero_div]
    unfold r
    rw [dif_pos hp,e]

theorem full_pair_limits (g : GaugeGroup) (hs : 0 < slope) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      WilsonRegularity (refineWilsonMesh (balancedFamily g slope) (m ∘ φ) (hm.comp hφ)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ G, FullTracePair g slope (balancedZ g slope) (m ∘ φ) (hm.comp hφ) (p ∘ q) G := by
  have b := balancedPair_bound g slope
  obtain ⟨φ,hφ,row,mesh,vol⟩ := pairKernel_limits _ b hm
  refine ⟨φ,hφ,refineWilsonMesh_regular (ravelTraceWilsonFamily_regular hs _) (hm.comp hφ),
    fun p hp => ?_⟩
  obtain ⟨q,hq,v⟩ := vol p hp
  choose z lim using v
  exact ⟨q,hq,full_pair_of_kernel hs b (hm.comp hφ) (hp.comp hq)
    (row := row) (z := z) mesh lim⟩

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.full_pair_limits
