import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordCompact

/-! # Moving a whole Wilson word across the reflection plane -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n : ℕ}

def advance {l : ℕ+} (x : Fin n → Site l) (k : ℕ) : Fin n → Site l :=
  fun i => x i + tsite l k

def Room (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) (k : ℕ) :=
  ∀ i, 1 ≤ siteTime (x i) ∧ siteTime (x i) + k + 2 ≤ (p+1)*(N+2)

theorem Room.fits {x : Sites g slope N p n} {k j : ℕ}
    (h : Room g slope N p x k) (hj : j ≤ k) :
    Fits g slope N p (advance x j) := by
  intro i
  obtain ⟨lo,hi⟩ := h i
  have eq : siteTime (advance x j i) = siteTime (x i)+j := by
    let l := ravelLattice g slope N p
    have lim : siteTime (x i)+j < l.val := by
      rw [show l.val = _ from ravel_lattice_even (g := g) slope N p]
      omega
    change ((x i timeAxis + (Pi.single timeAxis (j : ZMod l.val) : Site l) timeAxis)
      : ZMod l.val).val = _
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (x i timeAxis),← Nat.cast_add]
    exact ZMod.val_natCast_of_lt lim
  rw [eq]
  omega

def costAt (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) (k : ℕ) :=
  pairing g slope N p (word g slope N p (advance x k)) (word g slope N p (advance x k))

set_option maxHeartbeats 650000 in
theorem shifted_entry {x : Sites g slope N p n} {a b c k : ℕ}
    (room : Room g slope N p x k) (ha : a ≤ k) (hb : b ≤ k) (eq : a+b=2*c) :
    pairing g slope N p (word g slope N p (advance x a)) (word g slope N p (advance x b)) =
      costAt g slope N p x c := by
  let l := ravelLattice g slope N p
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  let z := tsite l a - tsite l c
  have top (i) : advance x c i + z = advance x a i := by
    unfold advance z
    abel
  have bottom (i) : reflSite (advance x c i) + z = reflSite (advance x b i) := by
    funext d
    by_cases h : d = timeAxis
    · subst d
      have h' : (a:ZMod l.val) + b = 2*(c:ZMod l.val) := by
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod l.val)) eq
      simp only [Pi.add_apply,reflSite_time,advance,tsite,Pi.single_eq_same,z,Pi.sub_apply]
      linear_combination h'
    · rw [Pi.add_apply,reflSite_space _ h,reflSite_space _ h]
      simp only [advance,Pi.add_apply,z,Pi.sub_apply,tsite,Pi.single_eq_of_ne h,
        sub_zero,add_zero]
  have hc := room.fits (show c ≤ k by omega)
  have hl := ravel_lattice_even (g := g) slope N p
  let F := fun U : Configuration g l =>
    word g slope N p (advance x c) (posPart U) *
    word g slope N p (advance x c) (mirPart U)
  refine Eq.trans ?_ (wilsonLaw_integral_shift z (W.beta N p) W.haar F)
  apply integral_congr_ae
  filter_upwards with U
  unfold F word placed
  apply congrArg₂ (· * ·)
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [clover_pos hl ((room.fits ha) i).1 ((room.fits ha) i).2,
      clover_pos hl (hc i).1 (hc i).2,clover_shift,top]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [clover_mir hl ((room.fits hb) i).1 ((room.fits hb) i).2,
      clover_mir hl (hc i).1 (hc i).2,clover_shift,bottom]

end
end Foundations.Substitutions.WilsonTick.CloverNative
