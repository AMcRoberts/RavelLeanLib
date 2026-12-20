import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutIdentity

/-! # Exact placement and preservation of the gaps under reflection -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}


variable {x : Fin n → Site l} {y : Fin b → Site l} {d : ℕ}

/-- A margin of d unused ticks at both ends of a strip. -/
def Strip (d c : ℕ) (x : Fin n → Site l) :=
  ∀ i, d ≤ siteTime (x i) ∧ siteTime (x i) + d + 1 ≤ c

def Apart (d : ℕ) (x : Fin n → Site l) :=
  ∀ i j, i ≠ j →
    siteTime (x i) + d ≤ siteTime (x j) ∨ siteTime (x j) + d ≤ siteTime (x i)

theorem forward_time (z : Site l) (h : siteTime z + c < l.val) :
    siteTime (z + tsite l c) = siteTime z + c := by
  change ((z timeAxis + (Pi.single timeAxis (c : ZMod l.val) : Site l) timeAxis)
    : ZMod l.val).val = _
  rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (z timeAxis),← Nat.cast_add]
  exact ZMod.val_natCast_of_lt h

theorem back_time (z : Site l) (h : siteTime z < c) (hc : c ≤ l.val) :
    siteTime (reflSite (z - tsite l c)) = c - (siteTime z + 1) := by
  have eq : reflSite (z - tsite l c) timeAxis =
      ((c - (siteTime z + 1) : ℕ) : ZMod l.val) := by
    rw [reflSite_time,Pi.sub_apply,tsite,Pi.single_eq_same,Nat.cast_sub h,Nat.cast_succ,
      siteTime,ZMod.natCast_zmod_val]
    ring
  rw [siteTime,eq,ZMod.val_natCast_of_lt (by omega : c - (siteTime z + 1) < l.val)]

theorem fold_times (hx : Strip d c x) (hc : c+c ≤ l.val) (i : Fin n) :
    siteTime (foldBack c x (Fin.castAdd n i)) + siteTime (x i) + 1 = c ∧
    siteTime (foldBack c x (Fin.natAdd n i)) = siteTime (x i) + c := by
  have a := hx i
  simp only [foldBack,Fin.append_left,Fin.append_right,advance]
  rw [back_time _ (by omega) (by omega),forward_time _ (by omega)]
  omega

theorem Strip.fold (hx : Strip d c x) (hc : c+c ≤ l.val) :
    Strip d (c+c) (foldBack c x) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    have a := fold_times hx hc j <;> have z := hx j <;> omega

theorem Apart.fold (ax : Apart d x) (hx : Strip d c x) (hc : c+c ≤ l.val) :
    Apart d (foldBack c x) := by
  intro i j
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
    intro ne <;> have a := fold_times hx hc u <;> have b' := fold_times hx hc v <;>
    have p := hx u <;> have q := hx v
  · have h := ax u v (fun e => ne (congrArg (Fin.castAdd n) e))
    omega
  · omega
  · omega
  · have h := ax u v (fun e => ne (congrArg (Fin.natAdd n) e))
    omega

theorem attach_times (x : Fin n → Site l) (y : Fin b → Site l)
    (hc : ∀ i, siteTime (y i) + c < l.val) :
    (∀ i, siteTime (attach c x y (Fin.castAdd b i)) = siteTime (x i)) ∧
    (∀ j, siteTime (attach c x y (Fin.natAdd n j)) = siteTime (y j) + c) := by
  constructor
  · intro i; rw [attach,Fin.append_left]
  · intro j; rw [attach,Fin.append_right,advance,forward_time _ (hc j)]

theorem Strip.attach {H : ℕ} (hx : Strip d c x) (hy : Strip d (H-c) y)
    (hc : c ≤ H) (hl : H ≤ l.val) : Strip d H (Recut.attach c x y) := by
  have t := attach_times x y (c := c) (fun i => by have := hy i; omega)
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [t.1]; have := hx j; omega
  · rw [t.2]; have := hy j; omega

theorem Apart.attach {H : ℕ} (ax : Apart d x) (ay : Apart d y) (hx : Strip d c x)
    (hy : Strip d (H-c) y) (hc : c ≤ H) (hl : H ≤ l.val) :
    Apart d (Recut.attach c x y) := by
  have t := attach_times x y (c := c) (fun i => by have := hy i; omega)
  intro i j
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
    intro ne <;> simp only [t.1,t.2]
  · exact ax u v (fun e => ne (congrArg (Fin.castAdd b) e))
  · have := hx u; omega
  · have := hx v; omega
  · have h := ay u v (fun e => ne (congrArg (Fin.natAdd n) e))
    omega

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
