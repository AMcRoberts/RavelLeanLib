import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroMove

/-! # A first difference at the preceding arity controls the entire collar -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem collar_energy (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ half N p) {B : ℝ} {L j : ℕ} {y : Sites g slope N p n}
    (lp : 1 ≤ L) (dl : 16*L ≤ d) (fit : 2*H ≤ half N p)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (bound : ∀ z : Sites g slope N p n,
      Strip L (2*H) z → Apart (2*L+1) z → diag g slope N p z ≤ B)
    (hj : j ≤ L) :
    (L:ℝ)^2 * cost g slope N p (traceDiff (travel g slope N p y) 1 j) ≤ 2*B := by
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
  have b (i) (hi : i ≤ 12*L) : costAt g slope N p z i ≤ B :=
    (diag_eq hz (room.fits hi)).symm.trans_le (bound _ (pass i hi).1 (pass i hi).2)
  have e (i) : travel g slope N p z (6*L+i) = travel g slope N p y i := by
    unfold travel z
    rw [← advance_add,centered]
  have eq : traceDiff (travel g slope N p z) 1 (6*L+j) =
      traceDiff (travel g slope N p y) 1 j := by
    rw [diff_translate,funext e]
  rw [← eq,difference_center hz _ _ _ one_pos]
  have h := difference_mass hs hz big room lp (k := 1) (i := 6*L+j) (by omega) (by omega)
  refine le_trans h ?_
  linarith only [b (6*L+j-L*1) (by omega),b (6*L+j+L*1) (by omega),
    sq_nonneg (moment g slope N p z).re]

theorem anchor_energy (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ half N p) {B : ℝ} {L j : ℕ} {y : Sites g slope N p n}
    {x : Site (ravelLattice g slope N p)}
    (lp : 1 ≤ L) (dl : 16*L ≤ d) (hd : Strip d c (fun _ : Fin 1 => x))
    (hc : c ≤ H) (fit : 3*H ≤ half N p)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (bound : ∀ z : Sites g slope N p n,
      Strip L (2*H) z → Apart (2*L+1) z → diag g slope N p z ≤ B)
    (hj : j < L) :
    (L:ℝ)^2 * (anchor g slope N p c x y j - anchor g slope N p c x y (j+1))^2 ≤
      2*B * secondMass g slope N p c x y := by
  have lo : 1 ≤ d := by omega
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have yroom : Room g slope N p y L := by
    intro i
    have a := strip i
    unfold half at *
    omega
  have fr : Fits g slope N p (returnWord c x y) :=
    walk_fit (y := (⟨n,y⟩ : Chain (ravelLattice g slope N p))) lo hd strip (by omega)
  have attachFit (v : Sites g slope N p n) (hv : Fits g slope N p v)
      (sz : ∀ i, siteTime (v i)+2+c ≤ half N p) :
      Fits g slope N p (attach c (fun _ : Fin 1 => x) v) := by
    have st : Strip 1 (half N p-c) v := by
      intro i
      have h := hv i
      have h' := sz i
      omega
    have hx : Strip 1 c (fun _ : Fin 1 => x) := by
      intro i
      obtain ⟨a,b⟩ := hd i
      exact ⟨lo.trans a,by omega⟩
    exact strip_fit le_rfl (hx.attach st (by omega) hl)
  have fy : Fits g slope N p y := strip_fit lo (strip_mono strip (by omega))
  have fx := attachFit y fy (fun i => by have := strip i; omega)
  have fi (a) (ha : a ≤ j+1) : Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y a)) := by
    apply attachFit _ (yroom.fits (by omega))
    intro i
    have e := strip i
    rw [advance,forward_time _ (by omega)]
    omega
  have q := anchor_bound hs hz (j := j) fx fi (fun a h => yroom.fits (by omega)) fr
  have nn : 0 ≤ secondMass g slope N p c x y := diag_nn hs hz fr
  refine (mul_le_mul_of_nonneg_left q (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (collar_energy hs hz big lp dl (by omega) strip apart bound hj.le) nn

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
