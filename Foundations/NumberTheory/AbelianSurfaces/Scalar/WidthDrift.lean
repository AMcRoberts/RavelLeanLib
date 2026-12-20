/- Ravel Project, various models
A finite-dimensional drift argument for changing widths. Coordinate tests
away from the readout need not converge or even remain bounded. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InflationDrift
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V]
local notation "D" => Module.Dual ℝ V

def quietTests (y : ℕ → V) : Submodule ℝ (D) where
  carrier := {f | Tendsto (fun i => f (y i)) atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    change Tendsto (fun i => f (y i)) atTop (𝓝 0) at hf
    change Tendsto (fun i => g (y i)) atTop (𝓝 0) at hg
    change Tendsto (fun i => f (y i) + g (y i)) atTop (𝓝 0)
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro r f hf
    change Tendsto (fun i => f (y i)) atTop (𝓝 0) at hf
    change Tendsto (fun i => r * f (y i)) atTop (𝓝 0)
    simpa only [mul_zero] using hf.const_mul r

def pullDifference (L : Module.End ℝ V) : Module.End ℝ (D) where
  toFun f := f.comp (L - LinearMap.id)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional ℝ V]

theorem reflect_quiet (L : Module.End ℝ V) (y : ℕ → V)
    (inj : Function.Injective (L - (LinearMap.id : Module.End ℝ V)))
    (stable : ∀ f ∈ quietTests y, pullDifference L f ∈ quietTests y)
    (f : D) (h : pullDifference L f ∈ quietTests y) : f ∈ quietTests y := by
  have onto := LinearMap.surjective_of_injective inj
  have sep : Function.Injective (pullDifference L) := by
    intro a b e
    ext x
    obtain ⟨z,rfl⟩ := onto x
    exact DFunLike.congr_fun e z
  let R : Module.End ℝ (quietTests y) := (pullDifference L).restrict stable
  have i : Function.Injective R := fun _ _ e => Subtype.ext (sep (congrArg Subtype.val e))
  have sur : Function.Surjective R := @LinearMap.surjective_of_injective ℝ (quietTests y) _ _ _ _ R i
  obtain ⟨g,hg⟩ := sur ⟨_,h⟩
  exact (sep (show pullDifference L g.val = pullDifference L f from
    congrArg Subtype.val hg)) ▸ g.property

theorem width_drift (L : Module.End ℝ V) (y : ℕ → V)
    (inj : Function.Injective (L - (LinearMap.id : Module.End ℝ V)))
    (transport :
      (∀ g : D, Tendsto (fun i => g (L (y i)) - g (y (i+1))) atTop (𝓝 0)) ∨
      (∀ g : D, Tendsto (fun i => g (L (y (i+1))) - g (y i)) atTop (𝓝 0)))
    (f : D) (c : ℝ) (lim : Tendsto (fun i => f (y i)) atTop (𝓝 c)) : c = 0 := by
  have zero (g : D) (b : ℝ) (t : Tendsto (fun i => g (y i)) atTop (𝓝 b)) :
      pullDifference L g ∈ quietTests y := by
    change Tendsto (fun i => g (L (y i) - y i)) atTop (𝓝 0)
    simp only [map_sub]
    have next : Tendsto (fun i => g (y (i+1))) atTop (𝓝 b) :=
      (tendsto_add_atTop_iff_nat 1).mpr t
    rcases transport with h|h
    · simpa only [sub_add_sub_cancel,sub_self,add_zero] using (h g).add (next.sub t)
    · apply (tendsto_add_atTop_iff_nat 1).mp
      simpa only [sub_add_sub_cancel,sub_self,add_zero] using (h g).add (t.sub next)
  exact tendsto_nhds_unique lim (show Tendsto (fun i => f (y i)) atTop (𝓝 0) from
    reflect_quiet L y inj (fun g h => zero g 0 h) f (zero f c lim))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
