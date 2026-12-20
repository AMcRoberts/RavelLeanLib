import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodSpectrum

/-! # The positive moments are the original periodic Wilson integrals -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


theorem push_product (f : Site l → ℝ) (c : ℕ) (x : Site l) (y : Chain l) :
    (∏ i, f ((push c x y).sites i)) =
      f x * ∏ i, f (y.sites i + tsite l c) := by
  change (∏ i : Fin (1+y.count), f (attach c (fun _ : Fin 1 => x) y.sites i)) = _
  simp only [attach,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.prod_univ_one,advance]

theorem walk_product (f : Site l → ℝ) (c : ℕ) (x : Site l) (y : Chain l) (a : ℕ) :
    (∏ i, f ((walk c x y (2*a)).sites i)) =
      (∏ j ∈ Finset.range a, (f (turn c x + tsite l (j*(c+c))) *
        f (x + tsite l c + tsite l (j*(c+c))))) *
        ∏ i, f (y.sites i + tsite l (2*a*c)) := by
  induction a generalizing f with
  | zero =>
    simp only [mul_zero,zero_mul,walk,Finset.range_zero,Finset.prod_empty,one_mul,
      tsite,Nat.cast_zero,Pi.single_zero,add_zero]
    rfl
  | succ a ih =>
    have s : side c x (2*a+1) = turn c x := if_neg (by omega)
    have t : side c x (2*a) = x := if_pos (by omega)
    rw [Nat.mul_succ,walk,walk,s,t,push_product,push_product (fun z => f (z + tsite l c))]
    have sh (z : Site l) : z + tsite l c + tsite l c = z + tsite l (c+c) := by
      rw [add_assoc,tsite,tsite,Nat.cast_add,Pi.single_add]
    simp only [sh]
    rw [ih (fun z => f (z + tsite l (c+c))),Finset.prod_range_succ']
    have add (i j : ℕ) : tsite l i + tsite l j = tsite l (i+j) := by
      simp only [tsite,Nat.cast_add,Pi.single_add]
    have next (j : ℕ) : tsite l (j*(c+c)) + tsite l (c+c) = tsite l ((j+1)*(c+c)) := by
      rw [Nat.succ_mul,add]
    have last : tsite l (2*a*c) + tsite l (c+c) = tsite l ((2*a+2)*c) := by
      rw [show (2*a+2)*c = 2*a*c+(c+c) by ring,add]
    simp only [zero_mul]
    have zero : tsite l 0 = 0 := by rw [tsite,Nat.cast_zero,Pi.single_zero]
    simp only [zero,add_zero,add_assoc,next,last]
    ring

theorem periodic_eq (hz : 0 < traceNormalization g slope N)
    (c k : ℕ) (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p)) :
    periodic g slope N p c k x y.sites = profile g slope N p c x y (2^(k+1)) := by
  unfold profile
  rw [twin_diag hz,pow_succ']
  unfold periodic
  apply integral_congr_ae
  filter_upwards with U
  rw [walk_product,pow_succ']

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
