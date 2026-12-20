import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutPower

/-! # Propagation of an excess through every admissible recut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d : ℕ}



variable {H k : ℕ}

theorem amplify (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hd : 1 ≤ d) (hx : Strip d c x) (ax : Apart d x)
    (hy : Strip d (H-c) y) (ay : Apart d y)
    (hc : c ≤ H) (fit : 2^k*H ≤ half N p)
    {A γ : ℝ} (ap : 0 < A) (gp : 0 < γ) (bounded : diag g slope N p y ≤ A)
    (large : A*γ < diag g slope N p (attach c x y)) :
    ∃ a : ℕ, a = 2^k*n + b ∧ ∃ z : Sites g slope N p a,
      Strip d (2^k*H) z ∧ Apart d z ∧ A*γ^(2^k) < diag g slope N p z := by
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have hc' := Nat.mul_le_mul_left (2^k) hc
  have le : H-c ≤ 2^k*H-2^k*c := by
    rw [← Nat.mul_sub]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have room := strip_mono hy (le.trans (Nat.sub_le_sub_right fit _))
  obtain ⟨j,je,z,inZ,az,price⟩ := repeated hs hz hd hx ax k (hc'.trans fit) room
  have out := inZ.attach (strip_mono hy le) hc' (fit.trans hl)
  have gap := az.attach ay inZ (strip_mono hy le) hc' (fit.trans hl)
  let t := attach (2^k*c) z y
  refine ⟨j+b,by rw [je],t,out,gap,?_⟩
  have ty := strip_mono room (Nat.sub_le _ _)
  have nn : 0 ≤ diag g slope N p y := diag_nn hs hz (strip_fit hd ty)
  have nt : 0 ≤ diag g slope N p t := diag_nn hs hz (strip_fit hd (strip_mono out fit))
  have power := pow_lt_pow_left₀ large (mul_pos ap gp).le (show 2^k ≠ 0 by positivity)
  have pay := (power.trans_le price).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn bounded (2^k-1)) nt)
  apply lt_of_mul_lt_mul_left _ (pow_nonneg ap.le (2^k-1))
  rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^k from Nat.one_le_pow _ _ (by decide)),← mul_pow]
  exact pay

theorem diag_permute (hz : 0 < traceNormalization g slope N)
    (x : Sites g slope N p n) (σ : Equiv.Perm (Fin n)) :
    diag g slope N p (x ∘ σ) = diag g slope N p x := by
  have e (f : Site (ravelLattice g slope N p) → ℝ) :
      (∏ i, f (join (x ∘ σ) (x ∘ σ) i)) = ∏ i, f (join x x i) := by
    simp only [join,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Function.comp_apply]
    exact congrArg₂ (· * ·) (Equiv.prod_comp σ (fun i => f (x i)))
      (Equiv.prod_comp σ (fun i => f (reflSite (x i))))
  rw [diag,diag,field_integral hz,field_integral hz,Complex.ofReal_re,Complex.ofReal_re]
  exact integral_congr_ae (Eventually.of_forall fun U =>
    e (fun z => scale g slope N p * (cloverEnergy z U - sliceMean (law g slope N p))))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
