import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonDifference

/-! # A translation collar around every separated physical tail -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem shrink_steps {s : ℝ} (sp : 0 < s) (sm : s < 1) :
    ∀ᶠ N : ℕ in atTop, let L := oddScale (s/16) N;
      1 ≤ L ∧ 16*L ≤ oddScale s N ∧ 6*L ≤ N+2 ∧ ((N:ℝ)+2) ≤ (64/s)*L := by
  have top : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  filter_upwards [(top.const_mul_atTop sp).eventually_ge_atTop 64] with N large
  let L := oddScale (s/16) N
  have e := oddScale_bounds (N := N) (by positivity : 0 ≤ s/16)
  change s*((N:ℝ)+2) ≥ 64 at large
  have lo : s/16 * ((N:ℝ)+2) - 1 ≤ 2*(L:ℝ)+1 := by exact_mod_cast e.1
  have hi : 2*(L:ℝ)+1 ≤ s/16 * ((N:ℝ)+2) + 1 := by exact_mod_cast e.2
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (by linarith : (1:ℝ) ≤ L)
  · unfold oddScale
    apply Nat.le_floor
    change ((16*L:ℕ):ℝ) ≤ _
    push_cast
    linarith
  · have b := mul_lt_mul_of_pos_right sm (show 0 < (N:ℝ)+2 by positivity)
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) N] : 6*(L:ℝ) ≤ (N:ℝ)+2)
  · rw [div_mul_eq_mul_div,le_div_iff₀ sp]
    linarith

theorem moving_collar {y : Fin n → Site l} {L : ℕ}
    (dl : 16*L ≤ d) (fit : 2*H ≤ l.val)
    (hy : Strip d H y) (ay : Apart (2*d+1) y)
    (j : ℕ) (hj : j ≤ 12*L) :
    Strip L (2*H) (advance (retreat y (6*L)) j) ∧
    Apart (2*L+1) (advance (retreat y (6*L)) j) := by
  have t (i : Fin n) : siteTime (retreat y (6*L) i) + 6*L = siteTime (y i) := by
    have a := hy i
    change ((y i timeAxis - (Pi.single timeAxis ((6*L:ℕ) : ZMod l.val) : Site l) timeAxis)
      : ZMod l.val).val + 6*L = _
    have le : 6*L ≤ (y i timeAxis).val := by change 6*L ≤ siteTime (y i); omega
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (y i timeAxis),← Nat.cast_sub le,
      ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (y i timeAxis).val_lt),Nat.sub_add_cancel le]
    rfl
  have eq (i : Fin n) : siteTime (advance (retreat y (6*L)) j i) + 6*L = siteTime (y i)+j := by
    have a := t i
    have b := hy i
    rw [advance,forward_time _ (by omega)]
    omega
  constructor
  · intro i
    have a := eq i
    have b := hy i
    omega
  · intro i j ne
    have a := eq i
    have b := eq j
    have g := ay i j ne
    omega

theorem diff_translate {X : Type} [Sub X] (f : ℕ → X) (i j k : ℕ) :
    traceDiff f k (i+j) = traceDiff (fun a => f (i+a)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [traceDiff.eq_2,traceDiff.eq_2,ih,Nat.add_assoc,ih]

theorem translated_insert {x : Site (ravelLattice g slope N p)} {y : Sites g slope N p n}
    (i k : ℕ) :
    traceDiff (inserted g slope N p c x (retreat y i)) k i =
    traceDiff (inserted g slope N p c x y) k 0 := by
  have e (j) : inserted g slope N p c x (retreat y i) (i+j) = inserted g slope N p c x y j := by
    rw [inserted,← advance_add,centered]
    rfl
  simpa only [Nat.add_zero,e] using diff_translate (inserted g slope N p c x (retreat y i)) i 0 k

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
