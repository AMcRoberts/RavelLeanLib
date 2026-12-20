import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpatialAction

/-! # Signed cells on finite amplitude intervals

Compare two clips on the very same occurrence set. This pays for continuous
test multipliers only after the two cutoffs have been fixed. The resulting
variation bound follows from the Wilson mesh quadrature and requires no
absolute bound on the entire unbounded tail.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open Bands
namespace WordBudget
variable {d : ℕ} {v : Letters d} {t : WilsonFamily.SeparatedTest d}

theorem test_bound (g : GaugeGroup) (slope : ℝ) (hm : StrictMono m) (ho : StrictMono o)
    (t : WilsonFamily.SeparatedTest d) :
    ∃ B > (0:ℝ), ∀ᶠ a in nested,
      (∑ x : Sites g slope (m a.2) (o a.1) d, ‖Recut.testWeights g slope t (m a.2) (o a.1) x‖) ≤ B := by
  let b := ‖∫ x, ((‖t x‖ : ℝ) : ℂ)‖
  refine ⟨b+1,by unfold b; positivity,?_⟩
  rw [eventually_curry_iff]
  filter_upwards [Bands.box_eventually (Bands.probe t) ho] with i hp
  let p := o i
  let P : ℕ+ := ⟨2*p+2,by omega⟩
  have supp : ∀ x, ((‖t x‖ : ℝ) : ℂ) ≠ 0 → ∀ j a,
      -((P:ℝ)/2) < x j a ∧ x j a < (P:ℝ)/2 := by
    intro x h j a
    have z : Bands.probe t x ≠ 0 := by
      change t x ≠ 0
      intro e
      simp [e] at h
    have q := hp x (subset_tsupport _ z) j a
    have e : (P:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rw [e]
    exact q
  let C := family g slope
  let B (N : ℕ) := (C.mesh N : ℂ) ^ (4*d) * ∑ x : Sites g slope N p d,
    ((‖t (locate C N p x)‖ : ℝ) : ℂ)
  have lim : Tendsto B atTop (𝓝 (∫ x, ((‖t x‖ : ℝ) : ℂ))) := by
    have h := (riemann_tendsto P (fun x => ((‖t x‖ : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp t.continuous.norm) supp).comp (tendsto_add_atTop_nat 1)
    simp only [Complex.ofReal_pow] at h
    exact h
  filter_upwards [hm.tendsto_atTop.eventually
    (lim.norm.eventually (gt_mem_nhds (lt_add_one b)))] with j e
  have q : ‖B (m j)‖ =
      ∑ x : Sites g slope (m j) p d, ‖Recut.testWeights g slope t (m j) p x‖ := by
    unfold B
    rw [norm_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _),Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (norm_mul _ _).symm
  exact q.symm.trans_le e.le

def band (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K L N p : ℕ) (x : Sites g slope N p d) :=
  Recut.testWeights g slope t N p x * (clip g slope v K N p x - clip g slope v L N p x)

theorem band_bound (g : GaugeGroup) (slope : ℝ) (hm : StrictMono m) (ho : StrictMono o)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) (K L : ℕ) :
    ∃ B > (0:ℝ), ∀ᶠ a in nested,
      (∑ x, ‖band g slope v t K L (m a.2) (o a.1) x‖) ≤ B := by
  obtain ⟨C,cp,cap⟩ := test_bound g slope hm ho t
  refine ⟨C*((K:ℝ)+L+1),by positivity,?_⟩
  filter_upwards [cap] with a bound
  apply le_trans _ (mul_le_mul_of_nonneg_right bound (show 0 ≤ (K:ℝ)+L+1 by positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have b (n : ℕ) : ‖clip g slope v n (m a.2) (o a.1) x‖ ≤ n := by
    unfold clip
    split
    · assumption
    rw [norm_zero]; positivity
  rw [band,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (b K) (b L)).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _)

def Grouped (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K L N p : ℕ) (δ ε : ℝ) :=
  let z := band g slope v t K L N p
  let pos := locate (family g slope) N p (d := d)
  ∃ f : Sites g slope N p d → Sites g slope N p d,
    (∀ x, z x ≠ 0 → pos (f x) ∈ tsupport t ∧ dist (pos x) (pos (f x)) < δ) ∧ bill z f ≤ ε

def GroupedBands (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  ∀ ε > (0:ℝ), ∃ k, ∀ K ≥ k, ∀ L ≥ k, ∀ δ > (0:ℝ),
    ∀ᶠ a in nested, Grouped g slope v t K L (m a.2) (o a.1) δ ε

theorem phase_cauchy (hm : StrictMono m) (ho : StrictMono o)
    (grouped : GroupedBands g slope m o v t) {ε : ℝ} (ep : 0 < ε) :
    ∃ k, ∀ K ≥ k, ∀ L ≥ k, ∀ u : Points d → ℂ, ∀ c : Continuous u,
      (∀ x, ‖u x‖ ≤ 1) → ∀ᶠ a in nested,
      ‖Bands.kernelSmear (Wordwise.clip g slope v K) (m a.2) (o a.1) (Bands.rotate t u c) -
        Bands.kernelSmear (Wordwise.clip g slope v L) (m a.2) (o a.1) (Bands.rotate t u c)‖ ≤ ε := by
  obtain ⟨k,glob⟩ := grouped _ (half_pos ep)
  refine ⟨k,?_⟩
  intro K low L high u cu one
  obtain ⟨B,bp,cap⟩ := band_bound g slope hm ho v t K L
  obtain ⟨δ,dp,near⟩ := Metric.uniformContinuousOn_iff.mp
    (t.hasCompactSupport.isCompact.uniformContinuousOn_of_continuous cu.continuousOn)
      (ε/2/B) (by positivity)
  filter_upwards [cap,glob K low L high δ dp] with a b good
  obtain ⟨f,place,pay⟩ := good
  let z := band g slope v t K L (m a.2) (o a.1)
  let point := locate (family g slope) (m a.2) (o a.1) (d := d)
  let w := fun x => u (point x)
  have e (x) (nz : z x ≠ 0) : ‖w x-w (f x)‖ ≤ ε/2/B := by
    have mem : point x ∈ tsupport t := by
      by_contra no
      have h : Recut.testWeights g slope t (m a.2) (o a.1) x = 0 :=
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport no)
      simp [z,band,h] at nz
    rw [← dist_eq_norm]
    exact (near _ mem _ (place x nz).1 (place x nz).2).le
  rw [Bands.rotate_sum,Bands.rotate_sum,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (dominates z w f (fun x => one _) e).trans
  have h := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ ε/2/B)
  rw [div_mul_cancel₀ _ bp.ne'] at h
  change bill z f ≤ ε/2 at pay
  change (∑ x, ‖z x‖) ≤ B at b
  change ε/2/B * (∑ x, ‖z x‖) ≤ ε/2 at h
  linarith only [h,pay]

def ScalarTails (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters d) (t : WilsonFamily.SeparatedTest d) :=
  (∀ p, (family g slope).suitable p t → ∀ ε > (0:ℝ), ∀ᶠ K in atTop,
    ∀ᶠ j in atTop, ‖highPart g slope v t 1 K (m j) p‖ ≤ ε) ∧
  (∀ ε > (0:ℝ), ∀ᶠ K in atTop, ∀ᶠ a in nested,
    ‖highPart g slope v t 1 K (m a.2) (o a.1)‖ ≤ ε)

theorem quiet_from_bands (hm : StrictMono m) (ho : StrictMono o)
    (scalar : ScalarTails g slope m o v t) (grouped : GroupedBands g slope m o v t) :
    Quiet g slope m o v t := by
  refine ⟨fun p hp ε ep => ?_,fun ε ep => ?_,fun ε ep => ?_⟩
  · simpa only [high_one] using scalar.1 p hp ε ep
  · simpa only [high_one,eventually_curry_iff] using scalar.2 ε ep
  obtain ⟨k,lim⟩ := phase_cauchy hm ho grouped ep
  exact ⟨k,fun K lo L hi u c h => eventually_curry_iff.mp (lim K lo L hi u c h)⟩

def BandControl (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ n : ℕ, 0 < n → ∀ v : Letters (n+1), ∀ t : WilsonFamily.SeparatedTest (n+1),
    Pinned g slope m o v t → Candidate (promote ∘ v) t →
    (∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)) →
    ScalarTails g slope m o v t ∧ GroupedBands g slope m o v t

theorem words (hg : g.IsSimple) (hs : 0 < slope) (S : Row g slope m o hm F)
    (control : BandControl g slope m o) : S.Wilson := by
  rcases word_alternative hg hs hm S.order S.recover with ok|bad
  · exact ok
  obtain ⟨n,np,a,t,loss,vis,_,can,_⟩ := bad
  have fail := (lose_iff hm (Nat.succ_pos n)).mpr vis
  have pin := pin_loss hg hs hm S.order fail
  have contact : ∀ h : n+1 = 2, Contact (h ▸ a) (h ▸ t) := by
    intro h
    have n1 : n = 1 := by omega
    subst n
    exact contact_needed hg hs hm S.order vis
  obtain ⟨x,y⟩ := control n np a t pin can contact
  exact (loss (quiet_from_bands hm S.order x y)).elim

end WordBudget
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.WordBudget.band_bound
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.WordBudget.words

