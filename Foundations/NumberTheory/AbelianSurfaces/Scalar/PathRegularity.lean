/- Ravel Project, various models
Continuous dependence of the analytic derivative on the representative,
including the finite part. No global choice of chart is required. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SectionJet
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti NumberField Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {F : Type} [Field F] [NumberField F] {K : Subgroup (FinitePart F)}
  (f : analyticSections K) {X : Type} [TopologicalSpace X]

theorem vary_section (op : IsOpen (K : Set (FinitePart F)))
    (a : ℝ → X → Arch F) (b : X → FinitePart F) (cb : Continuous b)
    (q : X → ℂ) (cq : Continuous q) (fixed : ∀ t x, normMultiplier F (a t x) = q x)
    (W : ℝ × X → Frames F)
    (cP : Continuous (fun z : ℝ × X => movingFrame (a z.1 z.2))) (cW : Continuous W)
    (flow : ∀ t x, HasDerivAt (fun s => movingFrame (a s x)) (W (t,x)) t) :
    Continuous (fun z : ℝ × X => deriv (fun s => adelic K f.val (a s z.2,b z.2)) z.1) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let P := fun y : ℝ × X => movingFrame (a y.1 y.2)
  obtain ⟨g,hg,eq⟩ := f.property (b z.2) (point (a z.1 z.2))
  change AnalyticAt ℂ g (P z) at hg
  change ∀ᶠ Z in 𝓝 (P z), ∀ y : FrameOrbit F, y.val.1 = Z →
    f.val.val y (b z.2) = y.val.2^3 * g Z at eq
  have cf : ContinuousAt (fun y => q y.2 ^ 3 * fderiv ℂ g (P y) (W y)) z :=
    ((cq.comp continuous_snd).continuousAt.pow 3).mul
      ((hg.fderiv.continuousAt.comp cP.continuousAt).clm_apply cW.continuousAt)
  apply cf.congr
  have near : ∀ᶠ y in 𝓝 z, (b z.2)⁻¹ * b y.2 ∈ K :=
    (continuous_const.mul (cb.comp continuous_snd)).continuousAt.eventually
      (op.eventually_mem (by simp))
  filter_upwards [near,cP.continuousAt.eventually hg.eventually_analyticAt,
    cP.continuousAt.eventually eq.eventually_nhds] with y hy ha he
  have der := (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    y.1 (flow y.1 y.2)
  have H := der.const_mul (q y.2 ^ 3)
  symm
  apply HasDerivAt.deriv
  apply H.congr_of_eventuallyEq
  filter_upwards [(flow y.1 y.2).continuousAt.eventually he] with t ht
  have e := f.val.property.2.1 (point (a t y.2)) (b z.2) _ hy
  rw [mul_inv_cancel_left] at e
  change f.val.val (point (a t y.2)) (b y.2) = q y.2 ^ 3 * g (movingFrame (a t y.2))
  rw [e,ht (point (a t y.2)) rfl]
  rw [← fixed t y.2]; rfl

theorem shift_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {h : ℝ → Y} (s : ℝ) {d : Y} (e : HasDerivAt (fun t => h (t+s)) d 0) :
    HasDerivAt h d s := by
  have k := HasDerivAt.comp_sub_const (f := fun t => h (t+s)) s s
    (by rw [sub_self]; exact e : HasDerivAt (fun t => h (t+s)) d (s-s))
  simpa using k

open scoped Classical
variable {v : InfinitePlace F}
omit [NumberField F] in
theorem clock_frames (v : InfinitePlace F) (k : ℝ → Arch F)
    (add : ∀ t s, k (t+s) = k t * k s)
    (away : ∀ w, w ≠ v → ∀ t, atPlace (infiniteRead w) (k t) = 1)
    (T : Four ℂ)
    (jet : ∀ l a, HasDerivAt (fun t => movingFrame (l * k t * a) v) (velocity v l a T) 0)
    (l a : Arch F) (s : ℝ) :
    HasDerivAt (fun t => movingFrame (l * k t * a))
      (Pi.single v (velocity v l (k s * a) T)) s := by
  classical
  apply hasDerivAt_pi.mpr
  intro w
  by_cases hw : w = v
  · subst w; rw [Pi.single_eq_same]
    apply shift_deriv s
    simp only [add,mul_assoc]
    have h := jet l (k s * a)
    simp only [mul_assoc] at h
    exact h
  · simp only [Pi.single_eq_of_ne hw,movingFrame,atPlace_mul,away w hw,Matrix.mul_one]
    exact hasDerivAt_const _ _

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
