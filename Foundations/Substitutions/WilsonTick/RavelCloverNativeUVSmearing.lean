import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVKernel

/-! # A single integrable density for the Wilson source in every volume -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

def inside (p : ℕ) (X : ℝ → ℝ) := (Ioc (0:ℝ) (((p:ℝ)+1)/2)).indicator X
def sheet (X : ℝ → ℝ) (u : ℝ) := stencil 0 u * X u
def grid (g : GaugeGroup) (slope : ℝ) (N p : ℕ) := inside p (atTime g slope N p)

theorem sheet_cap (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ b : ℝ → ℝ, Integrable b future ∧ ∀ᶠ N : ℕ in atTop, ∀ p, ∀ u : ℝ, 0 < u →
      ‖sheet (grid g slope N p) u‖ ≤ b u := by
  obtain ⟨C,cp,cap⟩ := critical_cap hg hs
  let D := (Ioc (0:ℝ) traceRadius).indicator density
  let K := (zoomWeight traceRadius)⁻¹
  have wp := zoomWeight_pos radius_pos radius_lt
  have kp : 0 < K := inv_pos.mpr wp
  have di : Integrable D volume := (integrable_indicator_iff measurableSet_Ioc).mpr density_mass.1
  refine ⟨fun u => C*D u+K*(Real.exp (-u)*u^7),
    ((di.const_mul C).restrict).add (integrableOn_exp_neg_mul_pow_seven.const_mul K),?_⟩
  filter_upwards [cap,scale_exact hg hs,oddScale_eventually radius_pos (p := 0)
    (by simpa using radius_lt)] with N b h hi p u up
  have dn : 0 ≤ D u := by
    apply indicator_nonneg
    exact fun _ hu => (density_pos hu).le
  have cn := zero_le_one.trans cp
  by_cases mem : u ∈ Ioc (0:ℝ) (((p:ℝ)+1)/2)
  · rw [sheet,grid,inside,indicator_of_mem mem,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (stencil_nn _ _),stencil,sub_zero,max_eq_left up.le]
    by_cases fit : u ≤ traceRadius
    · have e : Real.exp (-u) * (1 / 5040 * u ^ 7) ≤ u^7 := by
        have l := Real.exp_le_one_iff.mpr (neg_nonpos.mpr up.le)
        nlinarith only [mul_le_mul_of_nonneg_right l (pow_nonneg up.le 7),pow_nonneg up.le 7]
      refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans ?_
      rw [show D u = density u from indicator_of_mem (show u ∈ Ioc (0:ℝ) traceRadius from ⟨up,fit⟩) _]
      exact (b _ _ ⟨up,fit⟩).trans (le_add_of_nonneg_right (by positivity))
    have lim : 2*oddScale u N+1 ≤ (p+1)*(N+2) := by
      have a := (oddScale_bounds up.le N).2
      have e := mul_le_mul_of_nonneg_right mem.2 (by positivity : 0 ≤ (N:ℝ)+2)
      apply Nat.cast_le (α := ℝ) |>.mp
      push_cast at a ⊢
      nlinarith only [a,e,Nat.cast_nonneg (α := ℝ) p,Nat.cast_nonneg (α := ℝ) N,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) N)]
    have m : oddScale traceRadius N ≤ oddScale u N := Nat.floor_le_floor (by gcongr; linarith)
    have step := read_order (g := g) hs.le N p hi.1 m lim
    have q : |atTime g slope N p u| ≤ K := by
      rw [atTime,oddAddress,abs_of_nonneg step.1]
      exact step.2.trans (by unfold K; rw [← one_div,le_div_iff₀' wp]; exact (h p).1 _ radius_pos le_rfl hi.1)
    refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg cn dn))
    linarith only [show 0 ≤ K * Real.exp (-u) * u^7 by positivity]
  rw [sheet,grid,inside,indicator_of_notMem mem,mul_zero,norm_zero]
  positivity

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
