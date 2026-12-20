import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVAbsolute

/-! # No residual mass at zero along an arbitrary nested sequence of uniform cuts -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

namespace Recut
variable {d : ℝ} {k n : ℕ} {X Y : ℝ → ℝ}

abbrev corner (k : ℕ) (hk : 0 < k) : Choices 8 k := fun _ => ⟨0,hk⟩

structure Ladder where
  width : ℕ → ℝ
  radix : ℕ → ℕ
  pos : ∀ n, 0 < width n
  valid : ∀ n, 0 < radix n
  next : ∀ n, (radix n:ℝ)*width (n+1) = width n
  thin : Tendsto width atTop (𝓝 0)

namespace Ladder
variable (P : Ladder)

def shell (f : ℝ → ℝ → ℝ) (n : ℕ) :=
  ∑ w ∈ Finset.univ.erase (corner _ (P.valid n)),
    f (shift (P.width (n+1)) w) (P.width (n+1))

def root (X : ℝ → ℝ) (n : ℕ) :=
  difference (inserted X) (P.width n) 8 0

def released (X : ℝ → ℝ) := P.shell (fun s h => difference (inserted X) h 8 s)

theorem release_eq (X : ℝ → ℝ) (n : ℕ) :
    P.released X n = P.root X n - P.root X (n+1) := by
  have a := split (inserted X) (P.width (n+1)) (P.radix n) 8 0
  rw [P.next n,← Finset.add_sum_erase _ _ (Finset.mem_univ (corner _ (P.valid n)))] at a
  simp only [zero_add,show shift (P.width (n+1)) (corner _ (P.valid n)) = 0 by
    simp [shift]] at a
  unfold released shell root
  rw [a,add_sub_cancel_left]

theorem root_vanishes (x : Integrable (sheet X) future) :
    Tendsto (P.root X) atTop (𝓝 0) := by
  let f := fun n u => placedKernel (P.width n) 0 u * X u
  have a (n) : Integrable (f n) future := (placed_integral x le_rfl (P.pos n).le).1
  have q : Tendsto (fun n => ∫ u, f n u ∂future) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂future)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖sheet X u‖)
      (Eventually.of_forall fun n => (a n).aestronglyMeasurable) _ x.norm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u up
      have z := P.thin.const_mul 8
      rw [mul_zero] at z
      apply tendsto_const_nhds.congr'
      filter_upwards [z.eventually (gt_mem_nhds (show 0 < u from up))] with n h
      have e : 0+8*P.width n ≤ u := by simpa using h.le
      rw [show f n u = 0 by unfold f; rw [placedKernel_zero (P.pos n).le (Or.inr e),zero_mul]]
    refine Eventually.of_forall fun n => Eventually.of_forall fun u => ?_
    unfold f
    rw [sheet,norm_mul,norm_mul,Real.norm_of_nonneg (placedKernel_nonnegative (P.pos n).le _ _),
      Real.norm_of_nonneg (stencil_nn _ _)]
    exact mul_le_mul_of_nonneg_right (kernel_cap (P.pos n) _ _) (norm_nonneg _)
  rw [integral_zero] at q
  exact q.congr fun n => (placed_integral x le_rfl (P.pos n).le).2

theorem release_total (x : Integrable (sheet X) future) :
    Tendsto (fun k => ∑ n ∈ Finset.range k, P.released X n) atTop (𝓝 (P.root X 0)) := by
  have q := (P.root_vanishes x).const_sub (P.root X 0)
  rw [sub_zero] at q
  exact q.congr fun k => by simp_rw [P.release_eq]; rw [Finset.sum_range_sub']

end Ladder

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Ladder.release_total
