import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordDepth

/-! # Symmetric time averages dominate the central reflected word -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

variable {m : ℕ}

theorem midpoint (hs : 0 ≤ slope) {x : Sites g slope N p n}
    (room : Room g slope N p x (2*m)) {a b : ℕ} (eq : a+b=2*m) :
    2*costAt g slope N p x m ≤ costAt g slope N p x a + costAt g slope N p x b := by
  let X := word g slope N p (advance x a)
  let Y := word g slope N p (advance x b)
  have cx : Continuous X := word_cont _ _ _ _ _
  have cy : Continuous Y := word_cont _ _ _ _ _
  have q := (optimal_cost hs N p cx).1.2 _ cy
  have e : pairing g slope N p X Y = costAt g slope N p x m :=
    shifted_entry room (by omega) (by omega) eq
  rw [e] at q
  change 2*costAt g slope N p x m ≤ pairing g slope N p X X + pairing g slope N p Y Y
  have pX := pairing_nonneg hs N p cx
  have pY := pairing_nonneg hs N p cy
  apply le_of_sq_le_sq _ (add_nonneg pX pY)
  linarith only [q,sq_nonneg (pairing g slope N p X X - pairing g slope N p Y Y)]

def reflectedAverage (g : GaugeGroup) (slope : ℝ) (N p m : ℕ) (x : Sites g slope N p n) :=
  (∑ i : Fin (m+1), ∑ j : Fin (m+1),
    (moment g slope N p (join (advance x (2*i.val)) (advance x (2*j.val)))).re) /
      ((m:ℝ)+1)^2

theorem average_eq (hz : 0 < traceNormalization g slope N) {x : Sites g slope N p n}
    (room : Room g slope N p x (2*m)) :
    reflectedAverage g slope N p m x =
      (∑ i : Fin (m+1), ∑ j : Fin (m+1), costAt g slope N p x (i.val+j.val)) /
        ((m:ℝ)+1)^2 := by
  unfold reflectedAverage
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [joined_moment hz (room.fits (by omega)) (room.fits (by omega)),Complex.ofReal_re]
  exact shifted_entry room (by omega) (by omega) (by omega)

theorem average_dominates (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (room : Room g slope N p x (2*m)) :
    costAt g slope N p x m ≤ reflectedAverage g slope N p m x := by
  rw [average_eq hz room]
  apply (le_div_iff₀ (by positivity)).mpr
  let f := fun i j : Fin (m+1) => costAt g slope N p x (i.val+j.val)
  have re : (∑ i, ∑ j, f (Fin.rev i) (Fin.rev j)) = ∑ i, ∑ j, f i j := by
    refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
    exact Fintype.sum_equiv (Fin.revPerm) _ _ fun j => rfl
  have q : (∑ _i : Fin (m+1), ∑ _j : Fin (m+1), 2*costAt g slope N p x m) ≤
      ∑ i, ∑ j, (f i j + f (Fin.rev i) (Fin.rev j)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    apply midpoint hs room
    simp only [Fin.val_rev]
    omega
  simp only [Finset.sum_add_distrib,re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at q
  change costAt g slope N p x m * _ ≤ ∑ i, ∑ j, f i j
  linarith only [q]

end
end Foundations.Substitutions.WilsonTick.CloverNative
