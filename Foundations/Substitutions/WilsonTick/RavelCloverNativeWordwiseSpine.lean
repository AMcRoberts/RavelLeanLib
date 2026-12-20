import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseClassification

import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseCarry

/-! # Signed high amplitudes on the translation quotient, with no pruning -/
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

variable {n : ℕ}

def orbitCoefficient (g : GaugeGroup) (slope : ℝ) (t : WilsonFamily.SeparatedTest (n+1))
    (u : Points (n+1) → ℂ) (N p : ℕ) (z : Sites g slope N p n) :=
  ∑ x : Site (ravelLattice g slope N p),
    u (locate (family g slope) N p (tracePlacement _ n (z,x))) *
      Recut.testWeights g slope t N p (tracePlacement _ n (z,x))

def quotientTail (g : GaugeGroup) (slope : ℝ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (K N p : ℕ) : ℂ := by
  classical
  exact ∑ z ∈ Finset.univ.filter (fun z : Sites g slope N p n =>
    Function.Injective (traceOffsets z) ∧ (K:ℝ) < ‖entry g slope v N p (traceOffsets z)‖),
    orbitCoefficient g slope t u N p z * entry g slope v N p (traceOffsets z)

theorem high_quotient (hs : 0 < slope) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) (u : Points (n+1) → ℂ) (K N p : ℕ) :
    highPart g slope v t u K N p = quotientTail g slope v t u K N p := by
  classical
  unfold highPart quotientTail
  rw [← (tracePlacement (ravelLattice g slope N p) n).sum_comp,
    Fintype.sum_prod_type,Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  have aux {ι : Type} [Fintype ι] (f : ι → ℂ) (P : Prop) [Decidable P] :
      (if P then ∑ x, f x else 0) = ∑ x, if P then f x else 0 := by
    by_cases b : P <;> simp [b]
  rw [orbitCoefficient,Finset.sum_mul,aux]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : entry g slope v N p (tracePlacement _ n (z,x)) = entry g slope v N p (traceOffsets z) :=
    moment_translate hs N p (basis ∘ v) (traceOffsets z) x
  rw [contribution,e,mul_assoc]
  by_cases inj : Function.Injective (traceOffsets z)
  · simp only [inj,true_and]
    rfl
  have zero : Recut.testWeights g slope t N p (tracePlacement _ n (z,x)) = 0 := by
    by_contra ne
    have nz : orbitWeight g slope t N p z ≠ 0 := by
      apply ne_of_gt
      apply lt_of_lt_of_le (norm_pos_iff.mpr ne)
      exact Finset.single_le_sum (f := fun y => ‖Recut.testWeights g slope t N p
        (fun i => traceOffsets z i + y)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)
    exact inj (supported nz).1
  simp [zero]

def Whole (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (v : Letters (n+1))
    (t : WilsonFamily.SeparatedTest (n+1)) :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∃ p, (family g slope).suitable p t ∧ ∃ᶠ K in atTop, ∃ᶠ j in atTop,
        ε < ‖quotientTail g slope v t 1 K (m j) p‖) ∨
     (∃ᶠ K in atTop, ∃ u : Points (n+1) → ℂ, Continuous u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
        ∃ᶠ l in atTop, ∃ᶠ j in atTop, ε < ‖quotientTail g slope v t u K (m j) (o l)‖))

theorem whole_loss (hs : 0 < slope) {v : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}
    (bad : ¬ Quiet g slope m o v t) : Whole g slope m o v t := by
  simpa only [SignedLoss,Whole,high_quotient hs] using force_signed bad

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
