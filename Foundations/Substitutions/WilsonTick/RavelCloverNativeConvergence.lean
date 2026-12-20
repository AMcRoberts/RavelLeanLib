import Foundations.Substitutions.WilsonTick.RavelCloverNativeControl

/-! # Separated pairs and finite crossing bounds for the extended family -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set CompactlySupported
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

def PairLimit (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (hm : StrictMono m)
    (order : ℕ → ℕ) (G : Points 2 → ℂ) : Prop :=
  let C := refineWilsonMesh (family g slope) m hm
  AEStronglyMeasurable G volume ∧
    ∀ t : WilsonFamily.SeparatedTest 2,
      Integrable (fun x => t x * G x) volume ∧
      (∀ᶠ j in atTop, C.suitable (order j) t) ∧ ∃ row : ℕ → ℂ,
      (∀ p, C.suitable p t → Tendsto (fun N => C.smear N p (labels 1) t) atTop (𝓝 (row p))) ∧
      Tendsto (fun j => row (order j)) atTop (𝓝 (∫ x, t x * G x))

theorem weighted_exact {p : ℕ} (N : ℕ) (t : WilsonFamily.SeparatedTest 2)
    (hp : (criticalFamily g slope).suitable p t) :
    kernelSmear (kernel g slope) N p (weightedTest t hp) =
    (family g slope).smear N p (labels 1) t := by
  unfold kernelSmear WilsonFamily.smear kernel
  dsimp only
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let y := pairPlace (criticalFamily g slope) N p x
  let V := (family g slope).finiteMoment N p (labels 1) x
  change t y / (boxWeight p y : ℂ) * ((boxWeight p y : ℂ) * V) = t y * V
  by_cases h : y ∈ tsupport t
  · rw [← mul_assoc,div_mul_cancel₀ _ (boxWeight_ne hp _ h)]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_div,zero_mul,zero_mul]

theorem limit_of_kernel (hs : 0 < slope)
    (bd : PairBound (kernel g slope)) {φ o : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono o)
    {row : PairTest → ℕ → ℂ} {z : PairTest → ℂ}
    (mesh : ∀ t p, inBox p t →
      Tendsto (fun N => kernelSmear (kernel g slope) (φ N) p t) atTop (𝓝 (row t p)))
    (vol : ∀ t, Tendsto (fun j => row t (o j)) atTop (𝓝 (z t))) :
    ∃ G, PairLimit g slope φ hφ o G := by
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
    exact (mesh _ p b).congr fun n => weighted_exact (φ n) t h'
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


theorem limits (hg : g.IsSimple) (hs : 0 < slope) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      WilsonRegularity (refineWilsonMesh (family g slope) (m ∘ φ) (hm.comp hφ)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ G, PairLimit g slope (m ∘ φ) (hm.comp hφ) (p ∘ q) G := by
  have b := kernel_bound hg hs
  obtain ⟨φ,hφ,row,mesh,vol⟩ := pairKernel_limits _ b hm
  refine ⟨φ,hφ,refineWilsonMesh_regular (regular g hs) (hm.comp hφ),
    fun p hp => ?_⟩
  obtain ⟨q,hq,v⟩ := vol p hp
  choose z lim using v
  exact ⟨q,hq,limit_of_kernel hs b (hm.comp hφ) (hp.comp hq)
    (row := row) (z := z) mesh lim⟩


theorem retention_limit (hg : g.IsSimple) (hs : 0 < slope) {m : ℕ → ℕ} (hm : StrictMono m) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ,
      WilsonRegularity (refineWilsonMesh (family g slope) (m ∘ φ) (hm.comp hφ)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        (∃ G, PairLimit g slope (m ∘ φ) (hm.comp hφ) (p ∘ q) G) ∧
        ∀ t : ℝ, 0 < t → 2*t ≤ traceRadius → t ≤ 1/8 →
          (∃ᶠ i in atTop, ∃ᶠ j in atTop, 1/2 < zoomWeight traceRadius *
            axial g slope 1 (m (φ j)) (p (q i)) (oddAddress (m (φ j)) t)) ∨
          (∀ᶠ i in atTop, ∀ᶠ j in atTop, SmallCrossing g slope (m (φ j)) (p (q i)) t) := by
  obtain ⟨φ,hφ,reg,vol⟩ := limits hg hs hm
  refine ⟨φ,hφ,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,lim⟩ := vol p hp
  exact ⟨q,hq,lim,ordered_retention hg hs (hm.comp hφ) (p ∘ q)⟩

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.retention_limit
