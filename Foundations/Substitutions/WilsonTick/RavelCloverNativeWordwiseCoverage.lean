import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseBudget

/-! # Keep and charge the uncovered part of the original Wilson tail -/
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
variable {n b c R : ℕ} {s : ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

open scoped Classical in
def inside (g : GaugeGroup) (slope : ℝ) (b c R : ℕ) (s : ℝ)
    (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1))
    (u : Points (n+1) → ℂ) (K N p : ℕ) (z : Sites g slope N p n) :=
  if CutAt g slope N p b c R s (traceOffsets z) then active g slope v t u K N p z else 0

def exterior (g : GaugeGroup) (slope : ℝ) (b c R : ℕ) (s : ℝ)
    (v : Letters (n+1)) (t : WilsonFamily.SeparatedTest (n+1))
    (u : Points (n+1) → ℂ) (K N p : ℕ) :=
  ∑ z, (active g slope v t u K N p z - inside g slope b c R s v t u K N p z) *
    entry g slope v N p (traceOffsets z)

theorem covered_zero {v : Letters (n+1)} {t : WilsonFamily.SeparatedTest (n+1)}
    (cover : Covered g slope N p b c R s t) (u : Points (n+1) → ℂ) (K : ℕ) :
    exterior g slope b c R s v t u K N p = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro z _
  by_cases h : active g slope v t u K N p z = 0
  · simp [inside,h]
  simp [inside,active_cut cover h]

theorem coverage_power (hg : g.IsSimple) (hs : 0 < slope)
    (L : Joint g slope m o F G) (sp : 0 < s) (sm : s < 1)
    (v : Letters (n+1)) (native : ∀ i, promote (v i) = none) (b c R : ℕ) :
    WidthLoss g slope m o b R s ∨ WidthLoss g slope m o c R s ∨
    ∀ k : ℕ, 0 < k → ∀ᶠ a in nested, let N := m a.2; let p := o a.1;
      ∀ t : WilsonFamily.SeparatedTest (n+1), ∀ u : Points (n+1) → ℂ, ∀ K : ℕ,
        ‖quotientTail g slope v t u K N p - exterior g slope b c R s v t u K N p‖ ^ k ≤
          footprint g slope v t u K N p ^ k * ((N:ℝ)+2) := by
  classical
  rcases placed_moments hg hs L sp sm b c R with bad|bad|ok
  · exact .inl bad
  · exact .inr (.inl bad)
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  have far := L.meshMono.tendsto_atTop.comp nested_mesh
  refine .inr (.inr fun k kp => ?_)
  filter_upwards [ok k,far.eventually env,far.eventually (compression hg hs v)] with a bound e comp
  intro N p t u K
  let w := inside g slope b c R s v t u K N p
  let Z := fun z => entry g slope v N p (traceOffsets z)
  have eq : quotientTail g slope v t u K N p - exterior g slope b c R s v t u K N p =
      ∑ z, w z * Z z := by
    unfold quotientTail exterior
    rw [Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    change _ - (active _ _ _ _ _ _ _ _ z - w z) * Z z = w z * Z z
    rw [sub_mul]
    unfold active Z
    split <;> ring
  have cap (z) (nz : w z ≠ 0) : ‖Z z‖^k ≤ (N:ℝ)+2 := by
    have cut : CutAt g slope N p b c R s (traceOffsets z) := by
      by_contra no
      simp [w,inside,no] at nz
    have h : ‖Z z‖ ≤ ‖moment g slope N p (traceOffsets z)‖ := by
      have f := comp p (traceOffsets z)
      rw [show promote ∘ v = fun _ => none from funext native] at f
      exact f
    exact (pow_le_pow_left₀ (norm_nonneg _) h k).trans (bound _ (cut_placement e.2.2.1 cut))
  have le : (∑ z, ‖w z‖) ≤ footprint g slope v t u K N p := by
    refine Finset.sum_le_sum fun z _ => ?_
    unfold w inside
    split <;> simp
  rw [eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) k).trans
    ((sum_power w Z kp cap).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) le k) (by positivity)))

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
