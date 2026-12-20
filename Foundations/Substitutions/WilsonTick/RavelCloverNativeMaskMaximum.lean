import Foundations.Substitutions.WilsonTick.RavelCloverNativeMask

/-! # A maximizing pattern can be reflected without loss -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Masks
variable {l : ℕ+} {h : ℕ} {β : ℝ} (haar : Measure g.image) [IsProbabilityMeasure haar]

variable {D : ℝ} {d : Directions} {M : Mask l}

def Best (haar : Measure g.image) [IsProbabilityMeasure haar] (β D : ℝ)
    (d : Directions) (M : Mask l) :=
  ∀ e (T : Mask l), score haar β D e T ≤ score haar β D d M

theorem shift_score (β D : ℝ) (d : Directions) (M : Mask l) (a : Site l) :
    score haar β D d (fun x => M (x+a)) = score haar β D d M := by
  refine Eq.trans ?_ (wilsonLaw_integral_shift (-a) β haar (weight β D d M))
  -- Change the sign of the translation in the integration variable.
  apply integral_congr_ae
  filter_upwards with U
  unfold weight
  apply congrArg Real.exp
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun x => ?_
  change term β D d (fun x => M (x+a)) x U = term β D d M (x+a) (shiftConf (-a) U)
  simp [term,plaqEnergy_shiftConf]

theorem perm_score (β D : ℝ) (d : Directions) (M : Mask l) (σ : Equiv.Perm Axis) :
    score haar β D d (M ∘ permuteSite σ) = score haar β D (permuteDirections σ d) M := by
  refine Eq.trans (wilsonLaw_integral_permute σ β haar (weight β D d (M ∘ permuteSite σ))).symm ?_
  apply integral_congr_ae
  filter_upwards with U
  unfold weight
  apply congrArg Real.exp
  refine Fintype.sum_equiv (permuteSite σ) _ _ fun x => ?_
  simp [term,plaqEnergy_permute]

variable {haar}

theorem Best.shift (best : Best haar β D d M) (a : Site l) :
    Best haar β D d (fun x => M (x+a)) := by
  intro e T
  rw [shift_score]
  exact best e T

theorem Best.perm (best : Best haar β D d M) (σ : Equiv.Perm Axis) :
    Best haar β D ((permuteDirections σ).symm d) (M ∘ permuteSite σ) := by
  intro e T
  rw [perm_score,Equiv.apply_symm_apply]
  exact best e T

variable [haar.IsHaarMeasure]

theorem Best.replicate (best : Best haar β D d M) (hl : l.val = 2*h)
    (hh : 2 ≤ h) (hb : 0 ≤ β) :
    Best haar β D d (copy h M) := by
  intro e T
  have cut := cut_bound haar hl hh hb D d M
  have up := best d (copy h (mirror M))
  have cmp := cut.trans (mul_le_mul_of_nonneg_left up (score_nn _ _ _ _ _))
  have pos : 0 < score haar β D d M := by
    have q := best d (fun _ => false)
    exact lt_of_lt_of_le (by simp [score,weight,term]) q
  rw [sq] at cmp
  exact (best e T).trans (le_of_mul_le_mul_right cmp pos)

end Masks

end
end Foundations.Substitutions.WilsonTick.CloverNative
