import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVPaired

/-! # Normalized dilation of the trace leg on the common spectral carrier -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {U : Ultrafilter ℝ} {ν τ : Measure ℝ}


open scoped InnerProductSpace ENNReal
variable {μ : Measure ℝ}


def leg (hn : ρ (Iio 0) = 0) (u : ℕ) (x : TraceSpace ρ) :=
  (((2*(u:ℝ)+1)^4 : ℝ) : ℂ) • evolve hn (Nat.cast_nonneg u) x

def weightRatio (r : ℝ) (u : ℕ) :=
  Real.sqrt (zoomWeight (r*(2*(u:ℝ)+1)) / zoomWeight r)

theorem leg_limit {N p : ℕ → ℕ} {r : ℕ → ℝ} (run : Run g slope N p r) (u : ℕ) :
    Tendsto (fun i => weightRatio (r i) u) atTop (𝓝 ((2*(u:ℝ)+1)^4)) := by
  have h := (zoom_scale_ratio (Eventually.of_forall run.domain) run.small
    (by positivity : 0 < 2*(u:ℝ)+1)).sqrt
  rw [show (2*(u:ℝ)+1)^8 = ((2*(u:ℝ)+1)^4)^2 by ring,Real.sqrt_sq (by positivity)] at h
  exact h

theorem rescale_state (cut : HasEnergyCutoffs ρ) (hn : ρ (Iio 0) = 0)
    {r : ℝ} (rp : 0 < r) (small : r < 1) (u : ℕ) :
    uvState cut (mul_pos rp (by positivity : 0 < 2*(u:ℝ)+1)) =
      (weightRatio r u : ℂ) • evolve hn (mul_nonneg rp.le (Nat.cast_nonneg u)) (uvState cut rp) := by
  have pos := zoomWeight_pos rp small
  have s : weightRatio r u * Real.sqrt (zoomWeight r) =
      Real.sqrt (zoomWeight (r*(2*(u:ℝ)+1))) := by
    unfold weightRatio
    rw [← Real.sqrt_mul (by unfold zoomWeight; positivity),div_mul_cancel₀ _ pos.ne']
  rw [uvState,uvState,map_smul,smul_smul,← Complex.ofReal_mul,s,evolve_trace]
  have eq : r*(u:ℝ)+r/2 = r*(2*u+1)/2 := by ring
  have same (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (q : t = s) :
      traceState cut ht = traceState cut hs := by subst s; rfl
  exact congrArg (_ • ·) (same _ _ _ _ eq.symm)

theorem same_leg (hn : ρ (Iio 0) = 0) (x : TraceSpace ρ) :
    leg hn 1 x = x ∧ leg hn 2 x = x ↔ x = 0 := by
  constructor
  · rintro ⟨a,b⟩
    let T := evolve hn (Nat.cast_nonneg (α := ℝ) 1)
    change (((2*((1:ℕ):ℝ)+1)^4 : ℝ) : ℂ) • T x = x at a
    norm_num at a
    have e : (81:ℂ) • T x = x := by simpa using a
    have f : (625:ℂ) • T (T x) = x := by
      unfold T
      rw [← evolve_add]
      norm_num [leg] at b ⊢
      exact b
    have h : (6561:ℂ) • T (T x) = x := by
      rw [show (6561:ℂ)=81*81 by norm_num,mul_smul,← map_smul,e,e]
    have z : ((6561:ℂ)-625) • T (T x) = 0 := by rw [sub_smul,h,f,sub_self]
    have zz := (smul_eq_zero.mp z).resolve_left (by norm_num)
    exact f.symm.trans (by rw [zz,smul_zero])
  · rintro rfl
    simp [leg]

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
