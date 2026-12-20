import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutPrinciple

/-! # The forced copies form an exact two-insertion period -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def turn (c : ℕ) (z : Site l) := reflSite (z - tsite l c)

theorem twice_turn (z : Site l) (c : ℕ) :
    turn (c+c) (turn c z) = z + tsite l c ∧
    turn (c+c) (z + tsite l c) = turn c z := by
  have shift : tsite l (c+c) = tsite l c + tsite l c := by rw [tsite,tsite,Nat.cast_add,Pi.single_add]
  have rev : turn c z = reflSite z + tsite l c := by
    have q := past (z-tsite l c) c
    rw [sub_add_cancel] at q
    exact q.symm
  constructor
  · rw [rev,turn,shift,show reflSite z + tsite l c - (tsite l c + tsite l c) =
        reflSite z - tsite l c by abel]
    have q := past (reflSite z-tsite l c) c
    rw [sub_add_cancel,reflSite_reflSite] at q
    exact q.symm
  · unfold turn
    rw [shift,show z + tsite l c - (tsite l c + tsite l c) = z - tsite l c by abel]

def Symmetric (c : ℕ) (x : Fin n → Site l) :=
  ∀ f : Site l → ℝ, (∏ i, f (turn c (x i))) = ∏ i, f (x i)

theorem fold_symmetric (c : ℕ) (x : Fin n → Site l) :
    Symmetric (c+c) (foldBack c x) := by
  intro f
  have e : foldBack c x = Fin.append (fun i => turn c (x i)) (advance x c) := rfl
  simp only [e,Fin.prod_univ_add,Fin.append_left,Fin.append_right,advance,
    fun z => (twice_turn (l := l) z c).1,fun z => (twice_turn (l := l) z c).2]
  exact mul_comm _ _

theorem pairs_product (f : ℕ → ℝ) (m : ℕ) :
    (∏ i ∈ Finset.range m, (f (2*i)*f (2*i+1))) = ∏ i ∈ Finset.range (2*m), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ,ih,Nat.mul_succ,Finset.prod_range_succ,Finset.prod_range_succ,
      mul_assoc]

theorem Copies.periodic {x : Fin n → Site l} {z : Fin b → Site l}
    (steps : Copies c k x z) (s : Symmetric c x) (f : Site l → ℝ) :
    (∏ i, f (z i)) =
      ∏ j ∈ Finset.range (2^k), ∏ i, f (x i + tsite l (j*c)) := by
  induction steps with
  | start =>
    simp only [pow_zero,Finset.prod_range_one,zero_mul,tsite,Nat.cast_zero,Pi.single_zero,add_zero]
  | @fold n c k a x z next ih =>
    rw [ih (fold_symmetric c x),pow_succ',← pairs_product]
    refine Finset.prod_congr rfl fun j _ => ?_
    have q := s (fun y => f (y + tsite l (j*(c+c))))
    have e : foldBack c x = Fin.append (fun i => turn c (x i)) (advance x c) := rfl
    simp only [e,Fin.prod_univ_add,Fin.append_left,Fin.append_right,advance]
    rw [q,show 2*j*c = j*(c+c) by ring,
      show (2*j+1)*c = c+j*(c+c) by ring]
    have t : tsite l (c+j*(c+c)) = tsite l c + tsite l (j*(c+c)) := by
      rw [tsite,tsite,tsite,Nat.cast_add,Pi.single_add]
    simp only [t,add_assoc]

theorem Copies.single_period {x : Fin 1 → Site l} {z : Fin b → Site l}
    (steps : Copies c (k+1) x z) (f : Site l → ℝ) :
    (∏ i, f (z i)) = ∏ j ∈ Finset.range (2^k),
      (f (turn c (x 0) + tsite l (j*(c+c))) *
       f (x 0 + tsite l c + tsite l (j*(c+c)))) := by
  cases steps with
  | fold next =>
    rw [next.periodic (fold_symmetric _ _)]
    simp only [foldBack,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fin.prod_univ_one,
      advance,turn]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
