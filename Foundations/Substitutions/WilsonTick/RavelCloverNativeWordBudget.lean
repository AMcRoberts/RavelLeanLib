import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonSource

/-! # Cancellation on the full placed word, before taking absolute values

On each grid the cost is minimized over a finite set of maps of that
grid into itself. All occurrence indices remain in the sum. The test
multiplier is chosen only after the cutoff. Compactness is used on the
support of the physical test, never on an enlarged set of free translates.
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
variable {d N p K : ℕ} {v : Letters d} {t : WilsonFamily.SeparatedTest d}

section Finite
variable {A : Type} [Fintype A] [DecidableEq A]

def bill (z : A → ℂ) (f : A → A) :=
  ∑ y, ‖∑ x : A with f x = y, z x‖

theorem reindex (z u : A → ℂ) (f : A → A) :
    (∑ x, u (f x) * z x) = ∑ y, u y * (∑ x : A with f x = y, z x) := by
  have e := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := f) (fun _ _ => Finset.mem_univ _)
    (fun x => u (f x)*z x)
  rw [← e]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem dominates (z u : A → ℂ) (f : A → A) (h : ∀ x, ‖u x‖ ≤ 1)
    {η : ℝ} (near : ∀ x, z x ≠ 0 → ‖u x-u (f x)‖ ≤ η) :
    ‖∑ x, u x * z x‖ ≤ bill z f + η * ∑ x, ‖z x‖ := by
  have a : ‖∑ x, u (f x)*z x‖ ≤ bill z f := by
    rw [reindex]
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun y _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (h y)
  have b : ‖(∑ x, u x*z x) - ∑ x, u (f x)*z x‖ ≤ η * ∑ x, ‖z x‖ := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro x _
    by_cases e : z x = 0
    · simp [e]
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (near x e) (norm_nonneg _)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add a b)

end Finite

def charge (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) (x : Sites g slope N p d) :=
  if (K:ℝ) < ‖Wordwise.entry g slope v N p x‖ then contribution g slope v t N p x else 0

theorem total (g : GaugeGroup) (slope : ℝ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) (K N p : ℕ) :
    (∑ x, ‖charge g slope v t K N p x‖) = tailMass g slope v t K N p := by
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold charge
  split <;> simp

theorem supported {x : Sites g slope N p d} (h : charge g slope v t K N p x ≠ 0) :
    locate (family g slope) N p x ∈ tsupport t := by
  by_contra bad
  have e : Recut.testWeights g slope t N p x = 0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport bad)
  simp [charge,contribution,e] at h

def closeMap (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) (δ : ℝ) (f : Sites g slope N p d → Sites g slope N p d) :=
  ∀ x, charge g slope v t K N p x ≠ 0 →
    charge g slope v t K N p (f x) ≠ 0 ∧
    dist (locate (family g slope) N p x) (locate (family g slope) N p (f x)) < δ

open scoped Classical in
theorem finite_minimum (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) {δ : ℝ} (dp : 0 < δ) :
    ∃ f, closeMap g slope v t K N p δ f ∧
      ∀ h, closeMap g slope v t K N p δ h →
        bill (charge g slope v t K N p) f ≤ bill (charge g slope v t K N p) h := by
  let S := Finset.univ.filter (closeMap g slope v t K N p δ)
  have ne : S.Nonempty := ⟨id,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun x h => ⟨h,by simpa using dp⟩⟩⟩
  obtain ⟨f,hf,low⟩ := Finset.exists_min_image S (bill (charge g slope v t K N p)) ne
  exact ⟨f,(Finset.mem_filter.mp hf).2,fun h e => low h (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,e⟩)⟩

def small (g : GaugeGroup) (slope : ℝ) (v : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) (δ ε : ℝ) :=
  ∃ f, closeMap g slope v t K N p δ f ∧ bill (charge g slope v t K N p) f ≤ ε

theorem phase_price (hs : 0 < slope) {n : ℕ} (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1)
    (cu : Continuous u) {B ε : ℝ} (bp : 0 < B) (ep : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ K N p, tailMass g slope v t K N p ≤ B →
      small g slope v t K N p δ (ε/2) →
      ‖quotientTail g slope v t u K N p‖ ≤ ε := by
  obtain ⟨δ,dp,near⟩ := Metric.uniformContinuousOn_iff.mp
    (t.hasCompactSupport.isCompact.uniformContinuousOn_of_continuous cu.continuousOn)
      (ε/2/B) (by positivity)
  refine ⟨δ,dp,?_⟩
  rintro K N p cap ⟨f,place,pay⟩
  let z := charge g slope v t K N p
  let a := fun x => u (locate (family g slope) N p x)
  have approx (x) (h : z x ≠ 0) : ‖a x - a (f x)‖ ≤ ε/2/B := by
    rw [← dist_eq_norm]
    exact (near _ (supported h) _ (supported (place x h).1) (place x h).2).le
  have e : quotientTail g slope v t u K N p = ∑ x, a x*z x := by
    rw [← high_quotient hs,highPart]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold a z charge
    split <;> simp
  rw [e]
  apply (dominates z a f (fun _ => hu _) approx).trans
  have mass : (∑ x, ‖z x‖) ≤ B := (total g slope v t K N p).trans_le cap
  have bound := mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ ε/2/B)
  rw [div_mul_cancel₀ _ bp.ne'] at bound
  change bill z f ≤ ε/2 at pay
  linarith only [pay,bound]

/-- The variation bound may depend on K and need not tend to zero.
Only the signed sums within shrinking cells must disappear. -/
def Cells (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (v : Letters d)
    (t : WilsonFamily.SeparatedTest d) :=
  ∀ ε > (0:ℝ), ∀ᶠ K in atTop, ∃ B > (0:ℝ), ∀ δ > (0:ℝ),
    ∀ᶠ l in atTop, ∀ᶠ j in atTop,
      tailMass g slope v t K (m j) (o l) ≤ B ∧ small g slope v t K (m j) (o l) δ ε

def LocalControl (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ v : Letters (n+1), ∀ t : WilsonFamily.SeparatedTest (n+1),
    Pinned g slope m o v t → Candidate (promote ∘ v) t →
    (∀ h : n+1 = 2, Contact (h ▸ v) (h ▸ t)) →
    (∀ p, (family g slope).suitable p t → ∀ ε > (0:ℝ), ∀ᶠ K in atTop, ∀ᶠ j in atTop,
      ‖∑ x, charge g slope v t K (m j) p x‖ ≤ ε) ∧ Cells g slope m o v t

theorem controls_tails (hs : 0 < slope) (h : LocalControl g slope m o) :
    TailControl g slope m o := by
  intro n np v t pin cand contact ε ep
  obtain ⟨fixed,moving⟩ := h n np v t pin cand contact
  constructor
  · intro p fit
    filter_upwards [fixed p fit ε ep] with K a
    filter_upwards [a] with j b
    simpa only [← high_quotient hs,highPart,Pi.one_apply,one_mul,charge] using b
  filter_upwards [moving (ε/2) (half_pos ep)] with K a
  obtain ⟨B,bp,all⟩ := a
  intro u cu hu
  obtain ⟨δ,dp,pay⟩ := phase_price (g := g) hs v t u hu cu bp ep
  filter_upwards [all δ dp] with l good
  filter_upwards [good] with j p
  exact pay K _ _ p.1 p.2

end WordBudget
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.WordBudget.controls_tails

