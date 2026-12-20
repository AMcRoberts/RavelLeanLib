import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodMove

/-! # Both positive moment matrices for the actual repeated column -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem walk_strip {x : Site l} {y : Chain l} (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (fit : k*c+H ≤ l.val) :
    Strip d (k*c+H) (walk c x y k).sites := by
  induction k with
  | zero => simpa only [zero_mul,zero_add,walk] using hy
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    have h : Strip d c (fun _ : Fin 1 => side c x k) := by
      intro i
      unfold side
      split
      · exact hx i
      have a := hx i
      change d ≤ siteTime x ∧ siteTime x + d + 1 ≤ c at a
      unfold turn
      rw [back_time _ (by omega) (by omega)]
      omega
    rw [walk,Nat.succ_mul]
    exact h.attach (by rw [show k*c+c+H-c = k*c+H by omega]; exact ih (by omega))
      (by omega) fit

variable {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}

theorem walk_fit (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (fit : k*c+H ≤ half N p) :
    Fits g slope N p (walk c x y k).sites := by
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  exact strip_fit hd (strip_mono (walk_strip hx hy (fit.trans hl)) fit)

theorem walk_form (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (fit : k*c+H ≤ half N p)
    (q m : ℕ) (hq : 2 ≤ q) (inside : ∀ i : Fin m, 2*i.val+(q-2) ≤ k) :
    cutForm (fun j => profile g slope N p c x y (j-2)) q m := by
  intro v
  let u := fun i : Fin m => 2*i.val+(q-2)
  let X := fun i => word g slope N p (walk c x y (u i)).sites
  have cx (i) : Continuous (X i) := word_cont _ _ _ _ _
  have fy (i) : Fits g slope N p (walk c x y (u i)).sites :=
    walk_fit hd hx hy ((Nat.add_le_add_right (Nat.mul_le_mul_right c (inside i)) H).trans fit)
  have e (i j : Fin m) :
      pairing g slope N p (X i) (X j) = profile g slope N p c x y (i.val+j.val+q-2) := by
    refine Eq.trans ?_ (walk_gram hz c x y (i := u i) (j := u j) (by unfold u; omega))
    rw [overlap,joined_moment hz (fy i) (fy j),Complex.ofReal_re]
  have := law_prob g slope N p
  have pos := pairing_nonneg (g := g) hs N p
    (Y := fun U => ∑ i, v i * X i U) (continuous_finsetSum _ fun i _ => (cx i).const_mul _)
  refine pos.trans_eq ((SlicePacket.weighted_form (law g slope N p) X X cx cx v).trans ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change v i * v j * pairing g slope N p (X i) (X j) = _
  rw [e]
  ring

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
