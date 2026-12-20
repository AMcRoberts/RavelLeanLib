import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonWitness

/-! # A shared large response forces mass on the entire two-sided grid -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]

variable {D m : ℕ} {r : Fin D → ℝ} {u : I → Fin D → ℝ} {K : I → I → ℕ → ℝ}

theorem Resolves.grid (q : Resolves K m r u) (hm : 1 ≤ m) (o : I) :
    (∑ i, |K i o 1|)^2 ≤ (∑ i, ∑ j, |K i j 1|) * K o o 1 := by
  let v := fun i => if K i o 1 < 0 then (-1:ℝ) else 1
  let X := fun i => band r (u i) Finset.univ 1
  have gram (i j) : ⟪X i,X j⟫_ℝ = K i j 1 := q.band_inner i j (by omega)
  have a : ⟪combine X v,X o⟫_ℝ = ∑ i, |K i o 1| := by
    change ⟪∑ i, v i • X i,X o⟫_ℝ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,gram]
    unfold v
    split
    next h => rw [neg_one_mul,abs_of_neg h]
    next h => rw [one_mul,abs_of_nonneg (le_of_not_gt h)]
  have b : ⟪combine X v,combine X v⟫_ℝ ≤ ∑ i, ∑ j, |K i j 1| := by
    have unit (i) : |v i| = 1 := by unfold v; split <;> norm_num
    rw [combine_inner]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [gram]
    exact (le_abs_self _).trans_eq (by rw [abs_mul,abs_mul,unit,unit,mul_one,one_mul])
  have c := real_inner_mul_inner_self_le (combine X v) (X o)
  rw [a,← sq] at c
  exact c.trans (by rw [← gram o o]; exact mul_le_mul_of_nonneg_right b (real_inner_self_nonneg))

theorem grid_lower {t : ℕ} {K : Fin (25*t+1) → Fin (25*t+1) → ℕ → ℝ}
    {u : Fin (25*t+1) → Fin D → ℝ} (q : Resolves K m r u) (hm : 1 ≤ m)
    (pos : 0 < K 0 0 1) {S : Finset ℕ} (sz : S.card = t)
    (h : ∀ j ∈ S, ∃ hj : j < 25*t+1, K 0 0 1 / 64 < |K ⟨j,hj⟩ 0 1|) :
    (t:ℝ)^2 * K 0 0 1 ≤ 4096 * ∑ i, ∑ j, |K i j 1| := by
  let f := fun i : S => (⟨i.val,(h _ i.property).choose⟩ : Fin (25*t+1))
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg Fin.val e)
  have lo : (t:ℝ) * (K 0 0 1 / 64) ≤ ∑ i, |K i 0 1| := by
    calc
      _ = ∑ _ : S, K 0 0 1 / 64 := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,sz,nsmul_eq_mul]
      _ ≤ ∑ i : S, |K (f i) 0 1| :=
        Finset.sum_le_sum fun i _ => (h _ i.property).choose_spec.le
      _ ≤ _ := by
        rw [← Finset.sum_image (f := fun j => |K j 0 1|) inj.injOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  have z := (pow_le_pow_left₀ (by positivity) lo 2).trans (q.grid hm 0)
  apply le_of_mul_le_mul_right _ pos
  linarith only [z]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.grid_lower
