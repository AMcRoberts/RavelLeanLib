import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseOutcome

/-! # Power accounting on the complete translated high-amplitude set -/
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

open Recut
open CloverSplit (nested nested_mesh)
variable {n : ℕ}

open scoped Classical in
def active (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (K N p : ℕ)
    (z : Sites g slope N p n) :=
  if Function.Injective (traceOffsets z) ∧ (K:ℝ) < ‖entry g slope v N p (traceOffsets z)‖ then
    orbitCoefficient g slope t u N p z else 0

def footprint (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (K N p : ℕ) :=
  ∑ z, ‖active g slope v t u K N p z‖

theorem quotient_power (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (K N p : ℕ)
    {k : ℕ} (kp : 0 < k) (bound : ∀ z, active g slope v t u K N p z ≠ 0 →
      ‖entry g slope v N p (traceOffsets z)‖ ^ k ≤ (N:ℝ)+2) :
    ‖quotientTail g slope v t u K N p‖ ^ k ≤
      footprint g slope v t u K N p ^ k * ((N:ℝ)+2) := by
  classical
  let w := active g slope v t u K N p
  let Z := fun z => entry g slope v N p (traceOffsets z)
  have eq : quotientTail g slope v t u K N p = ∑ z, w z * Z z := by
    unfold quotientTail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold w active Z
    split <;> simp
  rw [eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) k).trans
    (sum_power w Z kp bound)

def Covered (g : GaugeGroup) (slope : ℝ) (N p b c R : ℕ) (s : ℝ)
    (t : WilsonFamily.SeparatedTest (n+1)) :=
  ∀ z : Sites g slope N p n, ∀ x : Site (ravelLattice g slope N p),
    t (locate (family g slope) N p (tracePlacement _ n (z,x))) ≠ 0 →
      CutAt g slope N p b c R s (traceOffsets z)

theorem active_cut {v : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}
    {u : Points (n+1) → ℂ} {z : Sites g slope N p n} {b c R : ℕ} {s : ℝ}
    (cover : Covered g slope N p b c R s t) (nz : active g slope v t u K N p z ≠ 0) :
    CutAt g slope N p b c R s (traceOffsets z) := by
  classical
  unfold active at nz
  split at nz
  · obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    apply cover z x
    intro zero
    have e : testWeights g slope t N p (tracePlacement _ n (z,x)) = 0 := by
      change ((family g slope).mesh N : ℂ)^(4*(n+1)) *
        t (locate (family g slope) N p (tracePlacement _ n (z,x))) = 0
      rw [zero,mul_zero]
    exact hx (mul_eq_zero.mpr (.inr e))
  · exact (nz rfl).elim

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
