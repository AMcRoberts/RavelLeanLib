import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVCommon

/-! # Closed time differences span the paired ultraviolet trace sector -/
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


def Ceiling (ρ : Measure ℝ) := ∀ t : ℝ, 0 < t → t^8 * energyRead ρ t ≤ 2

theorem paired_ceiling (a : TraceTouch ν) (b : Physical G U μ) : Ceiling (ν+μ) := by
  intro t ht
  rw [common_read a.cut b.2.2.1 ht,mul_add]
  exact (add_le_add (a.cap t ht) (b.2.2.2.1 t ht)).trans (by norm_num)

theorem fixed_free (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ) (bound : Ceiling ρ)
    {x : TraceSpace ρ} (fixed : ∀ u : ℝ, ∀ hu : 0 ≤ u, evolve hn hu x = x) : x = 0 := by
  apply probe_zero hn cut one_pos
  intro n
  let t := (n:ℝ)+1+1
  have tp : 0 < t := by unfold t; positivity
  let a := ‖⟪traceState cut tp,x⟫_ℂ‖^2
  by_contra ne
  have ap : 0 < a := pow_pos (norm_pos_iff.mpr ne) 2
  let u := 1 + 2*‖x‖^2/a
  have up : 0 ≤ u := by unfold u; positivity
  have q : 2*‖x‖^2/a < u := lt_one_add _
  have hp := add_pos_of_nonneg_of_pos up tp
  have e : ⟪traceState cut hp,x⟫_ℂ = ⟪traceState cut tp,x⟫_ℂ := by
    rw [← evolve_trace hn cut tp up,evolve_symm,fixed _ up]
  have b : a ≤ energyRead ρ ((u+t)+(u+t)) * ‖x‖^2 := by
    unfold a
    rw [← e,← traceState_norm cut hp,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  let w := u+t+(u+t)
  have wp : 1 ≤ w := by unfold w t; linarith [Nat.cast_nonneg (α := ℝ) n]
  have uw : u ≤ w^8 := (by unfold w; linarith : u ≤ w).trans (le_self_pow₀ wp (by decide))
  have h : w^8*a ≤ 2*‖x‖^2 := by
    refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ w^8)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound w (by linarith)) (sq_nonneg _)
  exact ((div_lt_iff₀ ap).mp (q.trans_le uw)).not_ge h

theorem closed_detect (hn : ρ (Iio 0) = 0) (cut : HasEnergyCutoffs ρ)
    (bound : Ceiling ρ) {a u : ℝ} (ap : 0 < a) (up : 0 < u) (x : TraceSpace ρ) :
    (∀ n, ⟪increment hn cut ap up n,x⟫_ℂ = 0) ↔ x = 0 :=
  ⟨fun z => fixed_free hn cut bound ((invisible_iff hn cut ap up x).mp z),
    fun z _ => by rw [z,inner_zero_right]⟩

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
