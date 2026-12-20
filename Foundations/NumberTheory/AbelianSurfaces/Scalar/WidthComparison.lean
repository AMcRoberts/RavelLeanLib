/- Ravel Project, various models
Comparison on one compatible arithmetic orbit, simultaneously for
all sequences of closed Laurent chains and all linear readouts. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MovingStrip
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Filter Topology PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "Probe" => Module.Dual ℝ (Fin n → ℝ)
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

theorem changing_width_comparison (hn : 3 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) :
    ∃ M : ℕ, ∃ hm : ∀ n ≥ M, absorbed A d n = absorbed A d M,
      (uniformFrames A d.basis ∧ ∀ x k, movingArea A d hm x k = 0) ∨
      (¬ uniformFrames A d.basis ∧ ∃ x : Index → Integral A p,
        (∀ k : ℕ, movingArea A d hm x k = k) ∧
        (∀ k j : ℕ, backRead A d (M+k) j (movingPoint A d x (M+k+j) (k+j)).val =
          (movingPoint A d x (M+k) k).val) ∧
        ∀ X : ℕ → Fin n → Lau n, (∀ k, bd (X k) = 0) →
        ∀ f : Probe,
        (¬ Tendsto (fun i => (f (moment ell (X i)) - movingArea A d hm x i) / (i:ℝ))
            atTop (𝓝 0)) ∨
        ((∃ g : Probe, ¬ Tendsto (fun i : ℕ =>
          (g (moment ell (infl sigma 1 (X i))) - g (moment ell (X (i+1)))) / i) atTop (𝓝 0)) ∧
         (∃ g : Probe, ¬ Tendsto (fun i : ℕ =>
          (g (moment ell (infl sigma 1 (X (i+1)))) - g (moment ell (X i))) / i) atTop (𝓝 0)))) := by
  obtain ⟨M,hm⟩ := largest_absorbed A d
  refine ⟨M,hm,?_⟩
  by_cases h : uniformFrames A d.basis
  · exact Or.inl ⟨h,fun x k => returning_cut A d hm (M+k) k le_rfl h _⟩
  obtain ⟨x,e⟩ := moving_witness A d hm h
  refine Or.inr ⟨h,x,e,fun k j => moving_back A d x (M+k) k j,?_⟩
  intro X cl f
  apply or_iff_not_imp_left.mpr
  intro r
  have t := (not_not.mp r).add (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_add] at t
  have slope : Tendsto (fun i => f (moment ell (X i)) / (i:ℝ)) atTop (𝓝 1) := by
    apply t.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    rw [e,sub_div,div_self (by positivity : (i:ℝ) ≠ 0),sub_add_cancel]
  by_contra! bad
  apply one_ne_zero (α := ℝ)
  apply slow_width_slope hn pisot det len X cl _ f 1 slope
  by_cases a : ∀ g : Probe, Tendsto (fun i : ℕ =>
      (g (moment ell (infl sigma 1 (X i))) - g (moment ell (X (i+1)))) / i) atTop (𝓝 0)
  · exact Or.inl a
  push Not at a
  exact Or.inr (bad a)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
