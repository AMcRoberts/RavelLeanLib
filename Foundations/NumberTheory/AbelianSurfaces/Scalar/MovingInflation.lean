/- Ravel Project, various models
Allow arbitrary new chains at each width, with sublinear transport errors.
No bound on the other moments of the chains is needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.WidthDrift
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MovingThread
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Filter Topology PisotSpec PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
section
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
local notation "D" => Module.Dual ℝ V

theorem shift_slope (s : ℕ → ℝ) (a : ℝ)
    (h : Tendsto (fun i => s i / i) atTop (𝓝 a)) :
    Tendsto (fun i : ℕ => s (i+1) / i) atTop (𝓝 a) := by
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  have r : Tendsto (fun i : ℕ => (1:ℝ) + (i:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have t := h'.mul r
  rw [mul_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with i hi
  push_cast
  field_simp

theorem sublinear_drift (L : Module.End ℝ V) (y : ℕ → V)
    (inj : Function.Injective (L - (LinearMap.id : Module.End ℝ V)))
    (err : (∀ g : D, Tendsto (fun i => (g (L (y i)) - g (y (i+1))) / (i:ℝ)) atTop (𝓝 0)) ∨
      (∀ g : D, Tendsto (fun i => (g (L (y (i+1))) - g (y i)) / (i:ℝ)) atTop (𝓝 0)))
    (f : D) (c : ℝ) (lim : Tendsto (fun i => f (y i) / (i:ℝ)) atTop (𝓝 c)) : c = 0 := by
  let z (i : ℕ) := (i:ℝ)⁻¹ • y i
  have test (g : D) (i : ℕ) : g (z i) = g (y i) / i := by
    simp [z,map_smul,div_eq_mul_inv,mul_comm]
  have pull (g : D) (i : ℕ) : g (L (z i)) = g (L (y i)) / i := test (g.comp L) i
  have trivialSlope (g : D) (b : ℝ) (t : Tendsto (fun i => g (z i)) atTop (𝓝 b)) :
      pullDifference L g ∈ quietTests z := by
    change Tendsto (fun i => g (L (z i) - z i)) atTop (𝓝 0)
    simp only [map_sub,pull,test] at t ⊢
    have shifted := shift_slope (fun i => g (y i)) b t
    have a : Tendsto (fun i => g (L (y i)) / (i:ℝ)) atTop (𝓝 b) := by
      rcases err with h|h
      · have r := (h g).add shifted
        simpa only [sub_div,sub_add_cancel,zero_add] using r
      · have r := (h g).add t
        simp only [sub_div,sub_add_cancel,zero_add] at r
        apply (tendsto_add_atTop_iff_nat 1).mp
        have u : Tendsto (fun i : ℕ => (1:ℝ) - 1 / (i+1 : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
            tendsto_one_div_add_atTop_nhds_zero_nat
        have rt := r.mul u
        rw [mul_one] at rt
        apply rt.congr'
        filter_upwards [eventually_gt_atTop 0] with i hi
        push_cast
        field_simp
        ring
    simpa using a.sub t
  exact tendsto_nhds_unique (show Tendsto (fun i => f (z i)) atTop (𝓝 c) by
    simpa only [test] using lim) (show Tendsto (fun i => f (z i)) atTop (𝓝 0) from
      reflect_quiet L z inj (fun g h => trivialSlope g 0 h) f
        (trivialSlope f c (by simpa only [test] using lim)))
end

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
local notation "Probe" => Module.Dual ℝ (Fin n → ℝ)

theorem slow_width_slope (hn : 3 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell)
    (X : ℕ → Fin n → Lau n) (cl : ∀ k, bd (X k) = 0)
    (err : (∀ g : Probe, Tendsto (fun i : ℕ =>
      (g (moment ell (infl sigma 1 (X i))) - g (moment ell (X (i+1)))) / i) atTop (𝓝 0)) ∨
      (∀ g : Probe, Tendsto (fun i : ℕ =>
      (g (moment ell (infl sigma 1 (X (i+1)))) - g (moment ell (X i))) / i) atTop (𝓝 0)))
    (f : Probe) (c : ℝ) (lim : Tendsto (fun i => f (moment ell (X i)) / i) atTop (𝓝 c)) :
    c = 0 := by
  have one (k : ℕ) : moment ell (infl sigma 1 (X k)) = inflationOp sigma beta (moment ell (X k)) := by
    rw [inflation_moment len 1 (cl k),pow_one,pow_one]
    rfl
  simp only [one] at err
  exact sublinear_drift _ (fun i => moment ell (X i)) (drift_injective hn pisot det) err f c lim
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
