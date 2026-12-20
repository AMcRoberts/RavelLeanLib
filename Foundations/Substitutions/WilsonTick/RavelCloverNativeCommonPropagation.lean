import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonMotion

/-! # Fifth differences on the input side of a potentially unbounded insertion -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem input_energy (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ half N p) {B : ℝ} {L : ℕ}
    (y : Sites g slope N p n) (lp : 1 ≤ L) (room : Room g slope N p y (12*L))
    (bound : ∀ j ≤ 12*L, diag g slope N p (advance y j) ≤ B) :
    (L:ℝ)^10 * cost g slope N p (traceDiff (travel g slope N p y) 5 (6*L)) ≤ 2*B := by
  rw [difference_center hz _ _ _ (by decide)]
  have a (j : ℕ) (hj : j ≤ 12*L) : costAt g slope N p y j ≤ B := by
    have e := bound j hj
    rw [diag_eq hz (room.fits hj)] at e
    exact e
  have h := difference_mass hs hz big room lp (k := 5) (i := 6*L) (by omega) (by omega)
  dsimp only at h
  refine le_trans h ?_
  linarith only [a (6*L-L*5) (by omega),a (6*L+L*5) (by omega),
    sq_nonneg (moment g slope N p y).re]

theorem propagate_five {D s B V W : ℝ} (dp : 0 < D) (sp : 0 < s)
    {L : ℕ} (le : D ≤ (64/s)*L) (nn : 0 ≤ V)
    (a : (L:ℝ)^10 * V ≤ 2*B)
    (b : W ≤ D^9 * V + ((2:ℝ)^5)^2 / D^1) :
    W ≤ ((64/s)^10*(2*B) + 1024)/D := by
  have z := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le le 10) nn)
  rw [mul_pow,mul_assoc] at z
  have h := z.trans (mul_le_mul_of_nonneg_left a (by positivity))
  rw [pow_one] at b
  rw [add_div]
  refine b.trans (add_le_add ?_ (by norm_num))
  apply (le_div_iff₀ dp).mpr
  exact le_trans (b := D^10 * V) (le_of_eq (by ring)) h

theorem five_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n}
    {L : ℕ} {B s : ℝ} (sp : 0 < s) (big : 3 ≤ half N p)
    (lp : 1 ≤ L) (dl : 16*L ≤ d) (fit : 2*H ≤ half N p)
    (le : ((N:ℝ)+2) ≤ (64/s)*L)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (operator : PacketEstimate g slope N p c L (2*H) n 1 x)
    (bound : ∀ z : Sites g slope N p n,
      Strip L (2*H) z → Apart (2*L+1) z → diag g slope N p z ≤ B) :
    cost g slope N p (traceDiff (inserted g slope N p c x y) 5 0) ≤
      ((64/s)^10*(2*B) + 1024)/((N:ℝ)+2) := by
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  let z := retreat y (6*L)
  have pass := moving_collar dl (fit.trans hl) strip apart
  have room : Room g slope N p z (12*L) := by
    have pad : Padded g slope N p (6*L) y := by
      intro i
      have a := strip i
      unfold half at *
      omega
    rw [show 12*L=2*(6*L) by omega]
    exact pad.room
  have before := input_energy hs hz big z lp room
    (fun j hj => bound _ (pass j hj).1 (pass j hj).2)
  have after := move_difference (k := 5) (i := 6*L) (y := z) operator
    (fun j h => (pass (6*L+j) (by omega)).1)
    (fun j h => (pass (6*L+j) (by omega)).2)
  unfold z at after
  rw [translated_insert] at after
  exact propagate_five (by positivity) sp le
    (pairing_nonneg hs N p (diff_continuous (fun _ => word_cont _ _ _ _ _) 5 (6*L)))
    before after

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
