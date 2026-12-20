import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroSlope

/-! # Dilation of a signed Wilson average or a large second moment -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem average_defect {f : ℕ → ℝ} {L t : ℕ} {S : ℝ} (lp : 0 < L) (tp : 0 < t)
    (sp : 0 ≤ S) (bd : ∀ j < t, (L:ℝ)^2 * (f j - f (j+1))^2 ≤ S) :
    (L:ℝ)^2 * (f 0 - meanAt t f 0)^2 ≤ (t:ℝ)^2 * S := by
  have a : ∀ j < t, |f (0+j) - f (0+j+1)| ≤ Real.sqrt S / L := by
    intro j hj
    rw [zero_add,le_div_iff₀' (by positivity : 0 < (L:ℝ))]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs]
    exact bd j hj
  have h := meanAt_gain tp f 0 (by positivity) a
  rw [← mul_div_assoc,le_div_iff₀' (by positivity : 0 < (L:ℝ))] at h
  have b := pow_le_pow_left₀ (by positivity) h 2
  rwa [mul_pow,sq_abs,mul_pow,Real.sq_sqrt sp] at b

theorem block_or_second (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n} {L t : ℕ} {B : ℝ}
    (bp : 0 ≤ B) (big : 3 ≤ half N p) (lp : 1 ≤ L) (dl : 16*L ≤ d)
    (hd : Strip d c (fun _ : Fin 1 => x)) (hc : c ≤ H) (fit : 3*H ≤ half N p)
    (strip : Strip d H y) (apart : Apart (2*d+1) y)
    (bound : ∀ z : Sites g slope N p n,
      Strip L (2*H) z → Apart (2*L+1) z → diag g slope N p z ≤ B)
    (tp : 0 < t) (tl : t ≤ L) :
    let S := firstMass g slope N p c x y
    S ≤ 4 * blockRead g slope N p c t 0 x y ∨
      (L:ℝ)^2 * S^2 < 8*B*(t:ℝ)^2 * secondMass g slope N p c x y := by
  intro S
  let X := inserted g slope N p c x y
  have cx (j) : Continuous (X j) := word_cont _ _ _ _ _
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have hn : 1 ≤ d := by omega
  have fx : Fits g slope N p (attach c (fun _ : Fin 1 => x) y) :=
    strip_fit hn (strip_mono (hd.attach (H := c+H) (by simpa using strip)
      (by omega) (by omega)) (by omega))
  have f (j) (hj : j < t) :
      Fits g slope N p (attach c (fun _ : Fin 1 => x) (advance y (0+j))) := by
    have shifted : Strip 1 (2*H) (advance y (0+j)) := by
      intro i
      have a := strip i
      rw [advance,forward_time _ (by omega)]
      omega
    have left : Strip 1 c (fun _ : Fin 1 => x) := fun i =>
      ⟨hn.trans (hd i).1,(Nat.add_le_add_right (Nat.add_le_add_left hn _) _).trans (hd i).2⟩
    exact strip_fit le_rfl (strip_mono
      (left.attach (H := c+2*H) (by simpa using shifted) (by omega) (by omega)) (by omega))
  have fr : Fits g slope N p (returnWord c x y) :=
    walk_fit (y := (⟨n,y⟩ : Chain (ravelLattice g slope N p))) hn hd strip (by omega)
  have nn : 0 ≤ secondMass g slope N p c x y := diag_nn hs hz fr
  have eq : cost g slope N p (X 0) = S := anchor_zero hz fx
  have sp : 0 ≤ S := diag_nn hs hz fx
  let M := meanAt t (anchor g slope N p c x y) 0
  have cs : M^2 ≤ blockRead g slope N p c t 0 x y * S := by
    have q := (optimal_cost hs N p (smooth_cont cx t 0)).1.2 _ (cx 0)
    rw [← block_identity hz f,← eq]
    have em : M = pairing g slope N p (smoothHalf g slope N p X t 0) (X 0) :=
      (pairing_mean X _ cx (cx 0) 0 t).symm
    rw [em]
    exact q
  have a := average_defect (f := anchor g slope N p c x y) lp tp (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) bp) nn)
      (fun j hj => anchor_energy hs hz big lp dl hd hc fit strip apart bound (hj.trans_le tl))
  rw [anchor_zero hz fx] at a
  change (L:ℝ)^2 * (S-M)^2 ≤ _ at a
  by_cases small : S/2 ≤ M
  · left
    have e := (pow_le_pow_left₀ (by positivity : 0 ≤ S/2) small 2).trans cs
    rcases sp.eq_or_lt with z|pos
    · have b : 0 ≤ blockRead g slope N p c t 0 x y := by
        rw [← block_identity hz f]
        exact pairing_nonneg hs N p (smooth_cont cx t 0)
      linarith
    apply le_of_mul_le_mul_right _ pos
    linarith only [e]
  right
  have z := pow_lt_pow_left₀ (by linarith : S/2 < S-M) (by positivity) (by decide : (2:ℕ) ≠ 0)
  linarith only [a,mul_lt_mul_of_pos_left z (by positivity : 0 < (L:ℝ)^2)]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.block_or_second
