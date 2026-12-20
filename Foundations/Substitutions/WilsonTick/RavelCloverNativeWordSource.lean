import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordTail

/-! # The full opposite word and the same finite spectral modes -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

open scoped InnerProductSpace
variable {d m : ℕ}

def feature (r w : Fin d → ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => Real.sqrt (w i) * r i ^ j

theorem feature_inner (r w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ℕ) :
    ⟪feature r w a,feature r w b⟫_ℝ = ∑ i, w i * r i^(a+b) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.inner_apply,pow_add]
  change Real.sqrt (w i) * r i^a * (Real.sqrt (w i) * r i^b) = _
  rw [show Real.sqrt (w i) * r i^a * (Real.sqrt (w i) * r i^b) =
    Real.sqrt (w i)^2 * (r i^a*r i^b) by ring,Real.sq_sqrt (hw i)]

theorem word_feature (hs : 0 ≤ slope) {x : Sites g slope N p n}
    (room : Room g slope N p x (4*m+2)) (r w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (e : ∀ k : ℕ, k ≤ 4*m → costAt g slope N p x (k+1) = ∑ i, w i*r i^k)
    (Y : halfField g slope N p → ℝ) (cy : Continuous Y) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖^2 ≤ pairing g slope N p Y Y ∧
      ∀ j : ℕ, j ≤ 2*m → ⟪u,feature r w j⟫_ℝ =
        pairing g slope N p (word g slope N p (advance x (2*j+1))) Y := by
  let X := fun j : Fin (2*m+1) => word g slope N p (advance x (2*j.val+1))
  let V := fun j : Fin (2*m+1) => feature r w j.val
  have gram (i j : Fin (2*m+1)) : pairing g slope N p (X i) (X j) = ⟪V i,V j⟫_ℝ := by
    unfold X V
    rw [shifted_entry (c := i.val+j.val+1) room (by omega) (by omega) (by omega),
      e _ (by omega),feature_inner r w hw]
  obtain ⟨u,hu,id⟩ := mixed_gram hs X (fun _ => word_cont _ _ _ _ _) V gram Y cy
  exact ⟨u,hu,fun j hj => id ⟨j,by omega⟩⟩

open scoped Classical in
def fastFeature (m : ℕ) (A : ℝ) (r w : Fin d → ℝ) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i => if Slow m A (r i) then 0 else feature r w j i

theorem fast_norm (m : ℕ) (A : ℝ) (r w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    ‖fastFeature m A r w j‖^2 = (∑ i, w i * r i^(2*j)) - retainedSum m A r w (2*j) := by
  classical
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply,retainedSum,Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply]
  by_cases h : Slow m A (r i)
  · simp [fastFeature,h]
  · simp only [fastFeature,WithLp.ofLp_toLp,if_neg h,sub_zero]
    change (Real.sqrt (w i)*r i^j)*(Real.sqrt (w i)*r i^j) = _
    rw [← sq,mul_pow,Real.sq_sqrt (hw i),← pow_mul,mul_comm j]

open scoped Classical in
theorem slow_value (A : ℝ) (r w : Fin d → ℝ) (j : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    ⟪u,feature r w j⟫_ℝ -
      (∑ i ∈ Finset.univ.filter (fun i => Slow m A (r i)), u i * Real.sqrt (w i) * r i^j)
        = ⟪u,fastFeature m A r w j⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_filter,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply,Real.inner_apply]
  by_cases h : Slow m A (r i) <;> simp [feature,fastFeature,h,mul_assoc]

end
end Foundations.Substitutions.WilsonTick.CloverNative
