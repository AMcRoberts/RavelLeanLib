import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutGrowth

/-! # A power saving on both sides of a mixed Wilson cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}

variable {b j : ℕ}

theorem mixed_cs (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (T : Family g slope) (i j : ℕ) :
    ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      ‖readWord T N p i j‖^2 ≤ ‖readWord T N p i i‖ * ‖readWord T N p j j‖ := by
  have top := L.meshMono.tendsto_atTop.comp nested_mesh
  filter_upwards [word_entry hg hs L T i j,word_entry hg hs L T i i,word_entry hg hs L T j j,
    (T i).fits L,(T j).fits L,top.eventually_ge_atTop 1] with a xy xx yy fi fj hn
  change 1 ≤ m a.2 at hn
  have big : 3 ≤ (o a.1+1)*(m a.2+2) :=
    (show 3 ≤ m a.2+2 by omega).trans (le_mul_of_one_le_left (by omega) (by omega))
  dsimp only
  rw [xy,xx,yy,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs]
  let X := observe T (m a.2) (o a.1) i
  let Y := observe T (m a.2) (o a.1) j
  have hx : PlaneLocal g slope (m a.2) (o a.1) X := field_local big fi.next_inside
  have hy : PlaneLocal g slope (m a.2) (o a.1) Y := field_local big fj.next_inside
  unfold History.kernel
  rw [abs_of_nonneg (plane_nonneg _),abs_of_nonneg (plane_nonneg _)]
  exact plane_cs X.continuous Y.continuous hx hy

theorem mixed_rate (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (si : Function.Injective (T i).time) (sj : Function.Injective (T j).time)
    (ni : (T i).arity = n+1) (nj : (T j).arity = b+1) (q : ℕ) :
    Tendsto (fun a : ℕ × ℕ => ‖readWord T (m a.2) (o a.1) i j‖^q /
      ((m a.2:ℝ)+2)^(4*(n+b)*q+1)) nested (𝓝 0) := by
  have h := (improved_rate hg hs L si ni q).mul (improved_rate hg hs L sj nj q)
  rw [mul_zero] at h
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [mixed_cs hg hs L T i j,h.eventually (gt_mem_nhds (sq_pos_of_pos he))]
    with a z u
  dsimp only at z u
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_not_ge
  intro bad
  apply u.not_ge
  refine (pow_le_pow_left₀ he.le bad 2).trans ?_
  rw [div_pow,div_mul_div_comm,← pow_add,← pow_mul,← pow_mul,
    Nat.mul_comm q 2,pow_mul,
    show (4*(n+b)*q+1)*2=8*n*q+1+(8*b*q+1) by ring,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) z q) (by positivity)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.mixed_rate
