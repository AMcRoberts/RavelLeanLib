import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVReceipt

/-! # Exact subdivision of every signed Wilson window, retaining all placements -/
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

namespace Recut
variable {d : ℝ} {k n : ℕ}

abbrev Choices (n k : ℕ) := Fin n → Fin k
def shift (d : ℝ) (w : Choices n k) := ∑ i, ((w i).val:ℝ)*d

theorem limits (hd : 0 ≤ d) (w : Choices n k) :
    0 ≤ shift d w ∧ shift d w + n*d ≤ n*((k:ℝ)*d) := by
  unfold shift
  refine ⟨Finset.sum_nonneg fun _ _ => by positivity,?_⟩
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show ((w i).val:ℝ)*d+d ≤ (k:ℝ)*d by
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (w i).isLt) hd)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using b

theorem step_sum (f : ℝ → ℝ) (t d : ℝ) (k : ℕ) :
    (∑ i : Fin k, (f (t+(i.val:ℝ)*d) - f (t+(i.val:ℝ)*d+d))) = f t-f (t+(k:ℝ)*d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    ring

theorem split (f : ℝ → ℝ) (d : ℝ) (k n : ℕ) (t : ℝ) :
    difference f (k*d) n t =
      ∑ w : Choices n k, difference f d n (t+shift d w) := by
  induction n generalizing t with
  | zero => simp [Choices,shift,difference]
  | succ n ih =>
    let F := fun u => difference f (k*d) n u
    let e : Fin k × Choices n k ≃ Choices (n+1) k := Fin.consEquiv (fun _ => Fin k)
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    change F t - F (t+k*d) = _
    rw [← step_sum F t d k]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold F
    rw [ih,ih,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have eq : shift d (e (i,w)) = (i.val:ℝ)*d + shift d w := by
      unfold shift
      rw [Fin.sum_univ_succ]
      simp [e]
    rw [eq]
    simp only [difference,← add_assoc,add_right_comm (t+(i.val:ℝ)*d) d]

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.split
