import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordAverage

/-! # Absolute comparisons at the original word positions -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

variable {m b : ℕ}

def retreat {l : ℕ+} (x : Fin n → Site l) (m : ℕ) : Fin n → Site l :=
  fun i => x i - tsite l m

def Padded (g : GaugeGroup) (slope : ℝ) (N p m : ℕ) (x : Sites g slope N p n) :=
  ∀ i, m+1 ≤ siteTime (x i) ∧ siteTime (x i) + m+2 ≤ (p+1)*(N+2)

theorem centered {l : ℕ+} (x : Fin n → Site l) (m : ℕ) :
    advance (retreat x m) m = x := by
  funext i
  exact sub_add_cancel _ _

theorem Padded.room {x : Sites g slope N p n} (pad : Padded g slope N p m x) :
    Room g slope N p (retreat x m) (2*m) := by
  intro i
  obtain ⟨lo,hi⟩ := pad i
  let l := ravelLattice g slope N p
  have lt : siteTime (x i) < l.val := (x i timeAxis).val_lt
  have h : siteTime (retreat x m i) = siteTime (x i) - m := by
    change ((x i timeAxis - (Pi.single timeAxis (m : ZMod l.val) : Site l) timeAxis)
      : ZMod l.val).val = _
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (x i timeAxis)]
    have hm : m ≤ (x i timeAxis).val := by change m ≤ siteTime (x i); omega
    rw [← Nat.cast_sub hm]
    exact ZMod.val_natCast_of_lt (show siteTime (x i)-m < l.val by omega)
  rw [h]
  omega

theorem Padded.fits {x : Sites g slope N p n} (pad : Padded g slope N p m x) :
    Fits g slope N p x := by
  have h := pad.room.fits (show m ≤ 2*m by omega)
  rw [centered] at h
  exact h

def blockPrice (g : GaugeGroup) (slope : ℝ) (N p m : ℕ) (x : Sites g slope N p n) :=
  reflectedAverage g slope N p m (retreat x m)

theorem block_comparison (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (pad : Padded g slope N p m x) :
    0 ≤ pairing g slope N p (word g slope N p x) (word g slope N p x) ∧
    pairing g slope N p (word g slope N p x) (word g slope N p x) ≤
      blockPrice g slope N p m x := by
  have h := average_dominates hs hz pad.room
  unfold costAt at h
  rw [centered] at h
  exact ⟨pairing_nonneg hs N p (word_cont _ _ _ _ _),h⟩

theorem mixed_block_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b} {k : ℕ}
    (px : Padded g slope N p m x) (py : Padded g slope N p k y) :
    ‖moment g slope N p (join x y)‖^2 ≤
      blockPrice g slope N p m x * blockPrice g slope N p k y := by
  rw [joined_moment hz px.fits py.fits,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have a := block_comparison hs hz px
  have b' := block_comparison hs hz py
  exact ((optimal_cost hs N p (word_cont g slope N p x)).1.2 _
    (word_cont g slope N p y)).trans (mul_le_mul a.2 b'.2 b'.1 (a.1.trans a.2))

theorem spectator_block_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (w : Spectator g slope N p) (pad : Padded g slope N p m w.y) :
    0 ≤ w.sizeSq ∧ w.sizeSq ≤ blockPrice g slope N p m w.y := by
  unfold Spectator.sizeSq
  rw [joined_moment hz w.fit w.fit,Complex.ofReal_re]
  exact block_comparison hs hz pad

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.mixed_block_bound
