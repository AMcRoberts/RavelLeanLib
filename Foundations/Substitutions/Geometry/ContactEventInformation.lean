import Foundations.Substitutions.Geometry.ContactEventFormula
import Foundations.Substitutions.Dynamics.ConditionalInformation

/-! The conditional uncertainty score on the ACTUAL Haar address process.
It measures information gained by a shared incoming plus occurrence. It is
not asserted to decrease in a class where noncoincidence is already certain. -/
namespace Foundations.Substitutions.Geometry

open MeasureTheory
open scoped ENNReal
open Foundations.Substitutions.Dynamics.ConditionalInformation

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

theorem addressProbability_real_sum (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) :
    (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b), (S.addressProbability μ e).toReal) = 1 := by
  have he := congrArg ENNReal.toReal (S.addressProbability_sum μ b (positive b))
  rw [ENNReal.toReal_sum (fun e _ => (S.addressProbability_lt_top μ positive e).ne),
    ENNReal.toReal_one] at he
  exact he

theorem formulaProbability_real_refinement (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) (P : ContactEventFormula Q B) :
    (S.formulaProbability μ b P).toReal =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        (S.addressProbability μ e).toReal *
          (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal := by
  have he := congrArg ENNReal.toReal (S.formulaProbability_refinement μ positive b P)
  have hf (e : E) : S.addressProbability μ e *
      S.formulaProbability μ (S.parent e) (S.formulaStep e P) ≠ ∞ :=
    ENNReal.mul_ne_top (S.addressProbability_lt_top μ positive e).ne
      ((S.formulaProbability_le_one μ _ (positive _) _).trans_lt ENNReal.one_lt_top).ne
  rw [ENNReal.toReal_sum (fun e _ => hf e)] at he
  simp_rw [ENNReal.toReal_mul] at he
  exact he

theorem contact_uncertainty_drift (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) (P : ContactEventFormula Q B) :
    uncertainty (S.formulaProbability μ b P).toReal -
      (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        (S.addressProbability μ e).toReal *
          uncertainty (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal) =
      ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
        (S.addressProbability μ e).toReal *
          ((S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal -
            (S.formulaProbability μ b P).toReal)^2 := by
  have he := uncertainty_drift_identity
    (Finset.univ.filter (fun e => S.letter e = b))
    (fun e => (S.addressProbability μ e).toReal)
    (fun e => (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal)
    (S.addressProbability_real_sum μ positive b)
  have hm : mean (Finset.univ.filter (fun e => S.letter e = b))
      (fun e => (S.addressProbability μ e).toReal)
      (fun e => (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal) =
        (S.formulaProbability μ b P).toReal :=
    (S.formulaProbability_real_refinement μ positive b P).symm
  rw [hm] at he
  exact he

theorem contact_uncertainty_strict (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) (P : ContactEventFormula Q B)
    (e : E) (valid : S.letter e = b)
    (reveals : (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal ≠
      (S.formulaProbability μ b P).toReal) :
    (∑ j ∈ Finset.univ.filter (fun j => S.letter j = b),
      (S.addressProbability μ j).toReal *
        uncertainty (S.formulaProbability μ (S.parent j) (S.formulaStep j P)).toReal) <
      uncertainty (S.formulaProbability μ b P).toReal := by
  have hp : 0 < (S.addressProbability μ e).toReal := ENNReal.toReal_pos
    (S.addressProbability_pos μ positive e).ne' (S.addressProbability_lt_top μ positive e).ne
  have he := uncertainty_strict_of_revealing_move
    (Finset.univ.filter (fun j => S.letter j = b))
    (fun j => (S.addressProbability μ j).toReal)
    (fun j => (S.formulaProbability μ (S.parent j) (S.formulaStep j P)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (S.addressProbability_real_sum μ positive b)
    e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid⟩) hp
  have hm : mean (Finset.univ.filter (fun j => S.letter j = b))
      (fun j => (S.addressProbability μ j).toReal)
      (fun j => (S.formulaProbability μ (S.parent j) (S.formulaStep j P)).toReal) =
        (S.formulaProbability μ b P).toReal :=
    (S.formulaProbability_real_refinement μ positive b P).symm
  rw [hm] at he
  exact he reveals

theorem contact_uncertainty_nonincrease (μ : Measure T) [μ.IsAddHaarMeasure]
    (positive : ∀ b, 0 < μ (S.tile b)) (b : B) (P : ContactEventFormula Q B) :
    (∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
      (S.addressProbability μ e).toReal *
        uncertainty (S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal) ≤
      uncertainty (S.formulaProbability μ b P).toReal := by
  have he := S.contact_uncertainty_drift μ positive b P
  have hn : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => S.letter e = b),
      (S.addressProbability μ e).toReal *
        ((S.formulaProbability μ (S.parent e) (S.formulaStep e P)).toReal -
          (S.formulaProbability μ b P).toReal)^2 :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  linarith

end SelfReplicatingTiling
end Foundations.Substitutions.Geometry
