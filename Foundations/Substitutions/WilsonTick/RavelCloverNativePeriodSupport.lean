import Foundations.Substitutions.WilsonTick.RavelCloverNativeCloverPressure

/-! # Injectivity and thermal cost of every alternating column profile -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem apart_injective {x : Fin n → Site l} (hd : 1 ≤ d) (ax : Apart d x) :
    Function.Injective x := by
  intro i j e
  by_contra ne
  have h := ax i j ne
  rw [e] at h
  omega

theorem join_injective {x : Sites g slope N p n} {y : Sites g slope N p b}
    (fx : Fits g slope N p x) (fy : Fits g slope N p y)
    (ix : Function.Injective x) (iy : Function.Injective y) :
    Function.Injective (join x y) := by
  have disj (i j) : x i ≠ reflSite (y j) := by
    intro z
    have a := fx i
    have b' := fy j
    have h := congrArg siteTime z
    rw [siteTime_refl,show (ravelLattice g slope N p).val = _ from
      ravel_lattice_even slope N p] at h
    omega
  intro i j
  refine Fin.addCases (fun u => ?_) (fun u => ?_) i <;>
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j <;>
    simp only [join,Fin.append_left,Fin.append_right] <;> intro e
  · exact congrArg _ (ix e)
  · exact (disj _ _ e).elim
  · exact (disj _ _ e.symm).elim
  · have eq := congrArg reflSite e
    simp only [reflSite_reflSite] at eq
    exact congrArg _ (iy eq)

theorem walk_apart {x : Site (ravelLattice g slope N p)}
    {y : Chain (ravelLattice g slope N p)}
    (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (ay : Apart (2*d+1) y.sites)
    (fit : k*c+H ≤ (ravelLattice g slope N p).val) :
    Apart (2*d+1) (walk c x y k).sites := by
  induction k with
  | zero => exact ay
  | succ k ih =>
    rw [Nat.succ_mul] at fit
    have prev : k*c+H ≤ (ravelLattice g slope N p).val := by omega
    have h : Strip d c (fun _ : Fin 1 => side c x k) := by
      intro i
      unfold side
      split
      · exact hx i
      have a := hx i
      change d ≤ siteTime x ∧ siteTime x+d+1 ≤ c at a
      unfold turn
      rw [back_time _ (by omega) (by omega)]
      omega
    rw [walk]
    exact (insert_window h (walk_strip hx hy prev) (ih prev) (by omega)).2

theorem profile_ceiling (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p c d H, ∀ x : Site (ravelLattice g slope N p),
      ∀ y : Chain (ravelLattice g slope N p),
      1 ≤ d → Strip d c (fun _ : Fin 1 => x) →
      Strip d H y.sites → Apart (2*d+1) y.sites →
      ∀ k : ℕ, k*c+H ≤ half N p →
      profile g slope N p c x y k ≤ (unitCost g slope C N p ^ 2)^(k+y.count) := by
  obtain ⟨C,cp,bnd⟩ := moment_ceiling hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [bnd] with N bound p c d H x y hd hx hy ay k fit
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have f := walk_fit hd hx hy fit
  have inj := apart_injective (show 1 ≤ 2*d+1 by omega) (walk_apart hx hy ay (fit.trans hl))
  refine (Complex.re_le_norm _).trans ((bound p _ _ (join_injective f f inj inj)).trans_eq ?_)
  rw [walk_count,← two_mul,pow_mul]
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.profile_ceiling
