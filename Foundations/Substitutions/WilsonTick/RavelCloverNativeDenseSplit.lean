import Foundations.Substitutions.WilsonTick.RavelCloverNativeSpikeHistory

/-! # A failed primitive forces large blocks at one end of every longer cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem local_prefixSum (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) {A : ℝ} (ap : 0 ≤ A)
    {t i : ℕ} (bd : cost g slope N p (smoothHalf g slope N p X t i) ≤ A^2)
    {Z : HalfRead g slope N p} (cz : Continuous Z) :
    |prefixSum (fun j => pairing g slope N p (X j) Z) i t| ≤
      t * (A * Real.sqrt (cost g slope N p Z)) := by
  rw [prefixSum_eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),← pairing_mean X _ cx cz]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (show 0 ≤ cost g slope N p Z from pairing_nonneg hs N p cz)]
  exact ((optimal_cost hs N p (smooth_cont cx t i)).1.2 _ cz).trans
    (mul_le_mul_of_nonneg_right bd (pairing_nonneg hs N p cz))

theorem local_primitive (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) {A : ℝ} (ap : 0 ≤ A)
    {i j t : ℕ} (ht : j+t ≤ N+2)
    (a : cost g slope N p (smoothHalf g slope N p X t (i+j)) ≤ A^2) (b : cost g slope N p (smoothHalf g slope N p X (j+t) i) ≤ A^2)
    {Z : HalfRead g slope N p} (cz : Continuous Z) :
    |prefixSum (fun j => pairing g slope N p (X j) Z) i j| ≤
      2*((N:ℝ)+2)*A * Real.sqrt (cost g slope N p Z) := by
  rw [prefixSum_sub _ i j t]
  refine (abs_sub _ _).trans ((add_le_add (local_prefixSum hs cx ap
    b cz) (local_prefixSum hs cx ap a cz)).trans ?_)
  rw [← add_mul]
  have le : ((j+t:ℕ):ℝ)+t ≤ 2*((N:ℝ)+2) := by exact_mod_cast (by omega : j+t+t ≤ 2*(N+2))
  exact (mul_le_mul_of_nonneg_right le (by positivity :
    0 ≤ A * Real.sqrt (cost g slope N p Z))).trans_eq (by ring)


theorem dense_split (hs : 0 ≤ slope) {X : ℕ → HalfRead g slope N p}
    (cx : ∀ i, Continuous (X i)) {A : ℝ} (ap : 0 ≤ A)
    (miss : ¬ PrimitiveBound g slope N p X A) :
    ∃ i j : ℕ, i+j ≤ N+2 ∧ 8*j ≤ N+2 ∧
      ∀ t, j+t ≤ N+2 →
        A^2 < cost g slope N p (smoothHalf g slope N p X t (i+j)) ∨
        A^2 < cost g slope N p (smoothHalf g slope N p X (j+t) i) := by
  unfold PrimitiveBound at miss
  push Not at miss
  obtain ⟨i,j,hij,hj,Z,cz,fail⟩ := miss
  refine ⟨i,j,hij,hj,?_⟩
  intro t ht
  by_contra! both
  exact fail.not_ge (local_primitive hs cx ap ht both.1 both.2 cz)

theorem many_widths {D j : ℕ} (big : 8 ≤ D) (hj : 8*j ≤ D) (P Q : ℕ → Prop)
    (hit : ∀ t, j+t ≤ D → P t ∨ Q (j+t)) :
    ∃ S : Finset ℕ, D ≤ 16*S.card ∧
      (∀ t ∈ S, D ≤ 8*t ∧ 2*t ≤ D) ∧ ((∀ t ∈ S, P t) ∨ (∀ t ∈ S, Q t)) := by
  classical
  let I := Finset.Icc ((D+7)/8) (3*D/8)
  have sz : D ≤ 8*I.card := by
    rw [show I.card = 3*D/8+1-(D+7)/8 by exact Nat.card_Icc _ _]
    omega
  have bounds (t) (ht : t ∈ I) : D ≤ 8*t ∧ 8*t ≤ 3*D := by
    obtain ⟨a,b⟩ := Finset.mem_Icc.mp ht
    omega
  let U := I.filter P
  let V := I.filter fun t => ¬ P t
  by_cases h : D ≤ 16*U.card
  · exact ⟨U,h,fun t ht => by have := bounds t (Finset.mem_filter.mp ht).1; omega,
      .inl (fun _ ht => (Finset.mem_filter.mp ht).2)⟩
  have count : U.card + V.card = I.card := Finset.card_filter_add_card_filter_not P
  refine ⟨V.image (j+·),?_,?_,.inr ?_⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)]
    omega
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    have := bounds u (Finset.mem_filter.mp hu).1
    omega
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hu
    have := bounds u a
    exact (hit u (by omega)).resolve_left b

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
