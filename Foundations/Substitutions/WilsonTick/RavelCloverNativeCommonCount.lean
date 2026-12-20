import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonStride

/-! # Counting distinct sites forced by a single large response -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem stride_count {P : ℕ → Prop} {t : ℕ}
    (h : ∀ a ≤ 5*t, ∃ j ∈ Finset.Icc 1 5, P (j*a)) :
    ∃ S : Finset ℕ, S.card = t ∧ ∀ u ∈ S, 4*t < u ∧ u ≤ 25*t ∧ P u := by
  classical
  let Q := Finset.Icc (4*t+1) (5*t)
  choose j hj hp using fun a : Q => h a (Finset.mem_Icc.mp a.property).2
  let f := fun a : Q => j a * a.val
  have lt (a b : Q) (ab : j a < j b) : f a < f b := by
    have e := Finset.mem_Icc.mp (hj b)
    have u := Finset.mem_Icc.mp a.property
    have v := Finset.mem_Icc.mp b.property
    unfold f
    calc
      _ ≤ j a * (5*t) := Nat.mul_le_mul_left _ u.2
      _ < j b * b.val := by
        nlinarith [Nat.mul_le_mul_right t (by omega : j a*5 ≤ j b*4),
          Nat.mul_le_mul_left (j b) v.1]
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy (j a) (j b) with z|z|z
    · exact (lt a b z).ne eq |>.elim
    · unfold f at eq
      rw [z] at eq
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (Finset.mem_Icc.mp (hj b)).1 eq)
    · exact (lt b a z).ne eq.symm |>.elim
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_coe]
    unfold Q
    rw [Nat.card_Icc]
    omega
  intro u hu
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  have e := Finset.mem_Icc.mp (hj a)
  have b := Finset.mem_Icc.mp a.property
  exact ⟨lt_of_lt_of_le (Nat.lt_of_succ_le b.1) (Nat.le_mul_of_pos_left _ e.1),
    (Nat.mul_le_mul e.2 b.2).trans_eq (by ring),hp a⟩

theorem difference_probe {X : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) (Z : HalfRead g slope N p) (cz : Continuous Z)
    (a i : ℕ) :
    traceDiff (fun j => pairing g slope N p (X j) Z) a i =
      pairing g slope N p (traceDiff X a i) Z := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih =>
    rw [traceDiff.eq_2,traceDiff.eq_2,pairing_diff_left
      (diff_continuous cx _ _) (diff_continuous cx _ _) cz,ih,ih]

theorem many_overlaps (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) {t : ℕ} {B : ℝ}
    (dp : 4 ≤ cost g slope N p (X 0)) (bp : 0 ≤ B)
    (small : (5*(t:ℝ))^10*B ≤ 1)
    (motion : ∀ j ≤ 25*t, cost g slope N p (traceDiff X 5 j) ≤ B) :
    ∃ S : Finset ℕ, S.card = t ∧ ∀ u ∈ S, 4*t < u ∧ u ≤ 25*t ∧
      cost g slope N p (X 0) / 64 < |pairing g slope N p (X u) (X 0)| := by
  let D := cost g slope N p (X 0)
  let f := fun j => pairing g slope N p (X j) (X 0)
  have pos : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) dp
  have bd (j) (hj : j ≤ 5*(5*t)) : |traceDiff f 5 j| ≤ Real.sqrt (B*D) := by
    rw [show traceDiff f 5 j = _ from difference_probe cx (X 0) (cx 0) 5 j]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact ((optimal_cost hs N p (diff_continuous cx 5 j)).1.2 _ (cx 0)).trans
      (mul_le_mul_of_nonneg_right (motion j (by omega)) pos.le)
  have pay : ((5*t:ℕ):ℝ)^5 * Real.sqrt (B*D) ≤ f 0 / 2 := by
    change _ ≤ D / 2
    push_cast
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (mul_nonneg bp pos.le),← pow_mul]
    change (5*(t:ℝ))^10 * (B * D) ≤ (D/2)^2
    change 4 ≤ D at dp
    nlinarith only [mul_le_mul_of_nonneg_right small pos.le,
      mul_le_mul_of_nonneg_right dp pos.le]
  apply stride_count
  intro a ha
  obtain ⟨j,hj,e⟩ := stride_large (Real.sqrt_nonneg _) (show 0 < f 0 from pos) bd pay ha
  refine ⟨j,hj,?_⟩
  exact e

theorem many_values (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ j, Continuous (X j)) {t : ℕ} {B : ℝ}
    (dp : 4 ≤ cost g slope N p (X 0)) (bp : 0 ≤ B)
    (small : (5*(t:ℝ))^10*B ≤ 1)
    (motion : ∀ j ≤ 25*t, cost g slope N p (traceDiff X 5 j) ≤ B) :
    ∃ S : Finset ℕ, S.card = t ∧ ∀ u ∈ S, 4*t < u ∧ u ≤ 25*t ∧
      cost g slope N p (X 0) < 4096 * cost g slope N p (X u) := by
  let D := cost g slope N p (X 0)
  let f := fun j => pairing g slope N p (X j) (X 0)
  have pos : 0 < D := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) dp
  obtain ⟨S,hS,all⟩ := many_overlaps hs cx dp bp small motion
  refine ⟨S,hS,fun u hu => ?_⟩
  obtain ⟨lo,hi,e⟩ := all u hu
  refine ⟨lo,hi,?_⟩
  have b := (optimal_cost hs N p (cx u)).1.2 _ (cx 0)
  change f u ^ 2 ≤ cost g slope N p (X u) * D at b
  change D / 64 < |f u| at e
  have q := pow_lt_pow_left₀ e (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs] at q
  apply lt_of_mul_lt_mul_right _ pos.le
  change D * D < 4096 * cost g slope N p (X u) * D
  linarith only [b,q]
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
