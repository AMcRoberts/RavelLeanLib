import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthTheorem

/-! # All orders on the same collar of a returned Wilson word -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem collar_jet (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ half N p) {B : ℝ} {L j W : ℕ} (kp : 0 < k) (inset : L*k ≤ W) {y : Sites g slope N p n}
    (lp : 1 ≤ L) (dl : 16*W ≤ d) (fit : 2*H ≤ half N p)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (bound : ∀ z : Sites g slope N p n,
      Strip W (2*H) z → Apart (2*W+1) z → diag g slope N p z ≤ B)
    (hj : j ≤ W) :
    (L:ℝ)^(2*k) * cost g slope N p (traceDiff (travel g slope N p y) k j) ≤ 2*B := by
  have wp : 1 ≤ W := le_trans (Nat.mul_pos lp kp) inset
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  let z := retreat y (6*W)
  have pass := moving_collar dl (fit.trans hl) strip apart
  have room : Room g slope N p z (12*W) := by
    have pad : Padded g slope N p (6*W) y := by
      intro i
      have a := strip i
      unfold half at *
      omega
    rw [show 12*W=2*(6*W) by omega]
    exact pad.room
  have b (i) (hi : i ≤ 12*W) : costAt g slope N p z i ≤ B :=
    (diag_eq hz (room.fits hi)).symm.trans_le (bound _ (pass i hi).1 (pass i hi).2)
  have e (i) : travel g slope N p z (6*W+i) = travel g slope N p y i := by
    unfold travel z
    rw [← advance_add,centered]
  have eq : traceDiff (travel g slope N p z) k (6*W+j) =
      traceDiff (travel g slope N p y) k j := by
    rw [diff_translate,funext e]
  rw [← eq,difference_center hz _ _ _ kp]
  have h := difference_mass hs hz big room lp (k := k) (i := 6*W+j) (by omega) (by omega)
  refine le_trans h ?_
  linarith only [b (6*W+j-L*k) (by omega),b (6*W+j+L*k) (by omega),
    sq_nonneg (moment g slope N p z).re]

theorem anchor_jet {A : ℝ} (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ half N p) {B : ℝ} {L W : ℕ} (kp : 0 < k) (inset : L*k ≤ W) {y : Sites g slope N p n}
    {x : Site (ravelLattice g slope N p)}
    (lp : 1 ≤ L) (dl : 16*W ≤ d) (hd : Strip d c (fun _ : Fin 1 => x))
    (hc : c ≤ H) (fit : 3*H ≤ half N p)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (bound : ∀ z : Sites g slope N p n,
      Strip W (2*H) z → Apart (2*W+1) z → diag g slope N p z ≤ B)

    (prim : PrimitiveBound g slope N p (inserted g slope N p c x y) A) :
    ∃ f : ℕ → ℝ, f 0 = firstMass g slope N p c x y ∧
      (∀ i t : ℕ, i+t ≤ W → 8*t ≤ N+2 → i+t ≤ N+2 →
       |prefixSum f i t| ≤ 2*((N:ℝ)+2)*A*Real.sqrt (f 0)) ∧
      ∀ j ≤ W, (L:ℝ)^(2*k) * (traceDiff f k j)^2 ≤
        2*B * secondMass g slope N p c x y := by
  have wp : 1 ≤ W := le_trans (Nat.mul_pos lp kp) inset
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have lo : 1 ≤ d := by omega
  have yroom : Room g slope N p y W := by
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
  have fi (a) (ha : a ≤ W) : Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y a)) := by
    apply attachFit _ (yroom.fits (by omega))
    intro i
    have e := strip i
    rw [advance,forward_time _ (by omega)]
    omega

  let Z := word g slope N p (returnWord c x y)
  let f := fun j => pairing g slope N p (travel g slope N p y j) Z
  have e (j) (hj : j ≤ W) : anchor g slope N p c x y j = f j :=
    anchor_moved hz fx (fi j hj) (yroom.fits hj) fr
  refine ⟨f,(e 0 (by omega)).symm.trans (anchor_zero hz fx),?_,?_⟩
  · intro i t it ht hit
    have h := prim i t hit ht (inserted g slope N p c x y 0) (word_cont _ _ _ _ _)
    have eq : prefixSum f i t = prefixSum (anchor g slope N p c x y) i t := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (e _ (by have := Finset.mem_range.mp hj; omega)).symm
    rw [eq,← e 0 (by omega)]
    exact h
  intro j hj
  have cv (i) : Continuous (travel g slope N p y i) := word_cont _ _ _ _ _
  have cw : Continuous Z := word_cont _ _ _ _ _
  have nn : 0 ≤ secondMass g slope N p c x y := diag_nn hs hz fr
  have bd := (optimal_cost hs N p (diff_continuous cv k j)).1.2 Z cw
  have ez : pairing g slope N p Z Z = secondMass g slope N p c x y :=
    (diag_eq hz fr).symm
  unfold f
  rw [difference_probe cv Z cw]
  change _ ≤ _ * pairing g slope N p Z Z at bd
  rw [ez] at bd
  refine (mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ (L:ℝ)^(2*k))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (collar_jet hs hz big kp inset lp dl (by omega) strip apart bound hj) nn

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
