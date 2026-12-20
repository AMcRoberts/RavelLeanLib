/- Ravel Project, various models
A single complex differential of the analytic adelic reading, evaluated
on real paths in the fixed-multiplier leaf. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.VerticalMotion
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Betti Matrix NumberField Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {F : Type} [Field F] [NumberField F] {K : Subgroup (FinitePart F)}
  (f : analyticSections K)

abbrev Frames (F : Type) [Field F] := InfinitePlace F → Frame

theorem section_germ (a : Arch F) (b : FinitePart F) :
    ∃ Φ : Frames F → ℂ, AnalyticAt ℂ Φ (movingFrame a) ∧
    ∀ᶠ P in 𝓝 (movingFrame a), ∀ c : Arch F, movingFrame c = P →
      normMultiplier F c = normMultiplier F a → adelic K f.val (c,b) = Φ P := by
  obtain ⟨g,hg,eq⟩ := f.property b (point a)
  refine ⟨fun z => normMultiplier F a ^ 3 * g z,analyticAt_const.mul hg,?_⟩
  filter_upwards [eq] with P hp
  intro c hc e
  exact (hp (point c) hc).trans (by change normMultiplier F c ^ 3 * g P = _; rw [e])

theorem section_differential (a : Arch F) (b : FinitePart F) :
    ∃ D : Frames F →L[ℂ] ℂ, ∀ (c : ℝ → Arch F) (U : Frames F) (s : ℝ),
      movingFrame (c s) = movingFrame a →
      (∀ᶠ t in 𝓝 s, normMultiplier F (c t) = normMultiplier F a) →
      HasDerivAt (fun t => movingFrame (c t)) U s →
      HasDerivAt (fun t => adelic K f.val (c t,b)) (D U) s := by
  obtain ⟨Φ,hΦ,eq⟩ := section_germ f a b
  refine ⟨fderiv ℂ Φ (movingFrame a),?_⟩
  intro c U s base fixed path
  have h := hΦ.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [← base] at h eq ⊢
  apply (h.comp_hasDerivAt s path).congr_of_eventuallyEq
  filter_upwards [path.continuousAt.eventually eq,fixed] with t ht hm
  exact ht (c t) rfl hm

theorem normalized_differential (η : Global F →* ℂ) (g : Global F) :
    ∃ D : Frames F →L[ℂ] ℂ, ∀ (c : ℝ → Global F) (U : Frames F) (s : ℝ),
      c s = g → (∀ t, (c t).2 = g.2) →
      (∀ t, normMultiplier F (c t).1 = normMultiplier F g.1) →
      (∀ t, η (c t) = η g) →
      HasDerivAt (fun t => movingFrame (c t).1) U s →
      HasDerivAt (fun t => adelic K f.val (c t) / η (c t)) (D U) s := by
  obtain ⟨D,h⟩ := section_differential f g.1 g.2
  refine ⟨(η g)⁻¹ • D,?_⟩
  intro c U s base finite fixed norm path
  have d := h (fun t => (c t).1) U s (by rw [base]) (Eventually.of_forall fixed) path
  have e := d.div_const (η g)
  rw [div_eq_mul_inv,mul_comm] at e
  apply e.congr_of_eventuallyEq
  filter_upwards with t
  rw [norm,← finite t]

theorem moving_differential (a : Arch F) (b : FinitePart F) (v : InfinitePlace F) :
    ∃ L : Frame →ₗ[ℂ] ℂ, ∀ (c : ℝ → Arch F) (U : Frame) (s : ℝ),
      c s = a → (∀ t, normMultiplier F (c t) = normMultiplier F a) →
      (∀ w, w ≠ v → ∀ t, movingFrame (c t) w = movingFrame a w) →
      HasDerivAt (fun t => movingFrame (c t) v) U s →
      HasDerivAt (fun t => adelic K f.val (c t,b)) (L U) s := by
  classical
  obtain ⟨D,h⟩ := section_differential f a b
  refine ⟨D.toLinearMap.comp (LinearMap.single ℂ (fun _ : InfinitePlace F => Frame) v),?_⟩
  intro c U s base fixed other path
  apply h c (Pi.single v U) s (by rw [base]) (Eventually.of_forall fixed)
  apply hasDerivAt_pi.mpr
  intro w
  by_cases hw : w = v
  · subst w; rw [Pi.single_eq_same]; exact path
  · simp only [other w hw, Pi.single_eq_of_ne hw]
    exact hasDerivAt_const _ _

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
