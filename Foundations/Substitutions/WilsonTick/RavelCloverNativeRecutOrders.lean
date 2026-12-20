import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutMinimal

/-! # Every first loss forces a column of copies on a bounded tail -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def Column (z : Site l) (x : Fin n → Site l) :=
  ∀ i a, a ≠ timeAxis → x i a = z a

theorem Column.fold {z : Site l} {x : Fin n → Site l} (h : Column z x) (c : ℕ) :
    Column z (foldBack c x) := by
  intro i a ha
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [foldBack,Fin.append_left,reflSite_space _ ha,Pi.sub_apply,tsite,
      Pi.single_eq_of_ne ha,sub_zero,h _ _ ha]
  · rw [foldBack,Fin.append_right,advance,Pi.add_apply,tsite,Pi.single_eq_of_ne ha,
      add_zero,h _ _ ha]

theorem Copies.column {x : Fin n → Site l} {y : Fin b → Site l}
    (steps : Copies c k x y) {z : Site l} (h : Column z x) : Column z y := by
  induction steps with
  | start => exact h
  | fold next ih => exact ih (h.fold _)

def Burst (g : GaugeGroup) (slope : ℝ) (N p d H k : ℕ)
    (c : ℕ) (x : Sites g slope N p 1) (y : Sites g slope N p b) (A γ : ℝ) :=
  ∃ a : ℕ, a = 2^k ∧ ∃ z : Sites g slope N p a, Copies c k x z ∧ Column (x 0) z ∧
    Strip d (2^k*H) (attach (2^k*c) z y) ∧ Apart d (attach (2^k*c) z y) ∧
    A*γ^(2^k) < diag g slope N p (attach (2^k*c) z y)

theorem column_amplify (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p 1} {y : Sites g slope N p b}
    (hd : 1 ≤ d) (hx : Strip d c x)
    (hy : Strip d (H-c) y) (ay : Apart (2*d+1) y)
    (hc : c ≤ H) (fit : 2^k*H ≤ half N p)
    {A γ : ℝ} (ap : 0 < A) (gp : 0 < γ) (bounded : diag g slope N p y ≤ A)
    (large : A*γ < diag g slope N p (attach c x y)) :
    Burst g slope N p d H k c x y A γ := by
  have ax : Apart d x := fun i j ne => (ne (Subsingleton.elim _ _)).elim
  have gaps : Apart d y := fun i j ne => by have h := ay i j ne; omega
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have hc' := Nat.mul_le_mul_left (2^k) hc
  have le : H-c ≤ 2^k*H-2^k*c := by
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have room := strip_mono hy (le.trans (Nat.sub_le_sub_right fit _))
  obtain ⟨j,je,z,inZ,az,pat,price⟩ := repeated_pattern hs hz hd hx ax k (hc'.trans fit) room
  have out := inZ.attach (strip_mono hy le) hc' (fit.trans hl)
  have gap := az.attach gaps inZ (strip_mono hy le) hc' (fit.trans hl)
  let t := attach (2^k*c) z y
  refine ⟨j,by simpa using je,z,pat,pat.column ?_,out,gap,?_⟩
  · intro i a _
    rw [Subsingleton.elim i 0]
  have ty := strip_mono room (Nat.sub_le _ _)
  have nn : 0 ≤ diag g slope N p y := diag_nn hs hz (strip_fit hd ty)
  have nt : 0 ≤ diag g slope N p t := diag_nn hs hz (strip_fit hd (strip_mono out fit))
  have power := pow_lt_pow_left₀ large (mul_pos ap gp).le (show 2^k ≠ 0 by positivity)
  have pay := (power.trans_le price).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn bounded (2^k-1)) nt)
  apply lt_of_mul_lt_mul_left _ (pow_nonneg ap.le (2^k-1))
  rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)),← mul_pow]
  exact pay


end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
