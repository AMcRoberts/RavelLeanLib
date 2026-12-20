import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedEnvelope

import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedScale

/-! # Vanishing lattice cost of a neighborhood of the equal-time plane -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


variable {t : WilsonFamily.SeparatedTest 2} {f : C(Points 2, ℝ)}

def padSum (g : GaugeGroup) (slope : ℝ) (f : C(Points 2, ℝ)) (J N p : ℕ) :=
  ∑ x : Sites g slope N p 2, ‖((family g slope).mesh N : ℂ)^(4*2)‖ *
    pad f J (locate (family g slope) N p x)

theorem pad_sum_limit (g : GaugeGroup) (slope : ℝ) (J : ℕ) (fit : tsupport f ⊆ box p) :
    Tendsto (fun N => padSum g slope f J N p) atTop (𝓝 (∫ x, pad f J x)) := by
  let P : ℕ+ := ⟨2*p+2,by omega⟩
  have supp : ∀ x, (pad f J x : ℂ) ≠ 0 → ∀ i a,
      -((P:ℝ)/2) < x i a ∧ x i a < (P:ℝ)/2 := by
    intro x hx i a
    have nz : f x ≠ 0 := by intro e; apply hx; simp [pad,e]
    have hp := fit (subset_tsupport _ nz)
    have eq : (P:ℝ)/2 = (p:ℝ)+1 := by
      change ((2*p+2:ℕ):ℝ)/2 = _
      push_cast
      ring
    rw [eq]
    exact hp i a
  have lim := (riemann_tendsto P (fun x => (pad f J x : ℂ))
    (Complex.continuous_ofReal.comp (pad_cont f J)) supp).comp (tendsto_add_atTop_nat 1)
  rw [integral_complex_ofReal] at lim
  refine (Complex.continuous_re.continuousAt.tendsto.comp lim).congr fun N => ?_
  let M := (family g slope).mesh N
  let z := fun x : Sites g slope N p 2 => pad f J (locate (family g slope) N p x)
  change ((↑(M^(4*2)) : ℂ) * ∑ x, (z x : ℂ)).re = ∑ x, ‖(M:ℂ)^(4*2)‖ * z x
  have mp : 0 ≤ M := by unfold M WilsonFamily.mesh; positivity
  rw [← Complex.ofReal_sum,← Complex.ofReal_mul,Complex.ofReal_re,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg mp,Finset.mul_sum]

def Eighth (t : WilsonFamily.SeparatedTest 2) :=
  ∃ A : ℝ, 0 < A ∧ ∀ x, ‖t x‖ ≤ A * ‖openClock x‖

theorem pad_pays (v : Letters 2) {A B : ℝ} (ap : 0 < A) (bp : 0 < B)
    (flat : ∀ x, ‖t x‖ ≤ A * ‖openClock x‖) (guard : Guard t f)
    {J : ℕ} (large : (J:ℝ)*B ≤ K)
    (price : ∀ z : Sites g slope N p 2,
      locate (family g slope) N p z ∈ tsupport t →
      ‖openClock (locate (family g slope) N p z)‖ * ‖entry g slope v N p z‖ ≤ B) :
    tailMass g slope v t K N p ≤ padSum g slope f J N p * (A*B) := by
  unfold tailMass padSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  let y := locate (family g slope) N p z
  have pad0 : 0 ≤ pad f J y := by have := guard.2.2 y; unfold pad; positivity
  have nn : 0 ≤ ‖((family g slope).mesh N:ℂ)^(4*2)‖ * pad f J y * (A*B) :=
    mul_nonneg (mul_nonneg (norm_nonneg _) pad0) (by positivity)
  split
  · next big =>
    by_cases mem : y ∈ tsupport t
    · let M := ‖entry g slope v N p z‖
      have h : ‖openClock y‖*M ≤ B := price z mem
      have high : (J:ℝ)*B < M := large.trans_lt big
      have small : (J:ℝ)*‖openClock y‖ ≤ 1 := by
        have mp : 0 < M := (by positivity : 0 ≤ (J:ℝ)*B).trans_lt high
        apply le_of_mul_le_mul_right _ mp
        rw [mul_assoc,one_mul]
        exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans high.le
      rw [contribution,norm_mul,Recut.testWeights,norm_mul,mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have q : ‖t y‖ * M ≤ A * B :=
        (mul_le_mul_of_nonneg_right (flat y) (norm_nonneg _)).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h ap.le)
      exact q.trans (le_mul_of_one_le_left (by positivity) (pad_large guard mem small))
    have e : Recut.testWeights g slope t N p z = 0 := mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport mem)
    rw [contribution,e,zero_mul,norm_zero]
    exact nn
  · exact nn

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
