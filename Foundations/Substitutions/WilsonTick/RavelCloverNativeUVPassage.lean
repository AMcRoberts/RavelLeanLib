import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVLeaf

/-! # One complete dyadic release, including its exact inner and outer endpoints -/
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

def exitKernel (d u : ℝ) := placedKernel (2*d) 0 u - placedKernel d 0 u

theorem exit_bounds (hd : 0 < d) (u : ℝ) :
    0 ≤ exitKernel d u ∧ exitKernel d u ≤ stencil 0 u ∧
      (u ≤ d ∨ 16*d ≤ u → exitKernel d u = 0) := by
  unfold exitKernel
  refine ⟨sub_nonneg.mpr ?_,(sub_le_self _ (placedKernel_nonnegative hd.le _ _)).trans
    (kernel_cap (by positivity) _ _),?_⟩
  · have a := split (fun x => stencil x u) d 2 8 0
    push_cast at a
    rw [placedKernel,placedKernel,a]
    have w := Finset.single_le_sum (f := fun i : Choices 8 2 => placedKernel d (0+shift d i) u)
      (fun i _ => placedKernel_nonnegative hd.le _ _) (Finset.mem_univ (corner 2 (by decide)))
    simpa only [placedKernel,show shift d (corner 2 (by decide))=0 by simp [shift],add_zero] using w
  rintro (lo|hi)
  · rw [placedKernel,placedKernel,outside_first (by positivity) (by linarith),
      outside_first hd (by linarith),sub_self]
  rw [placedKernel_zero (by positivity) (Or.inr (by linarith : 0+8*(2*d) ≤ u)),
    placedKernel_zero hd.le (Or.inr (by linarith : 0+8*d ≤ u)),sub_self]

def exitMass (X : ℝ → ℝ) (d : ℝ) :=
  difference (inserted X) (2*d) 8 0 - difference (inserted X) d 8 0

theorem exit_integral (x : Integrable (sheet X) future) (hd : 0 < d) :
    exitMass X d = ∫ u in Ioc d (16*d), exitKernel d u * X u := by
  obtain ⟨a,b⟩ := placed_integral x le_rfl (show 0 ≤ 2*d by positivity)
  obtain ⟨c,e⟩ := placed_integral x le_rfl hd.le
  rw [exitMass,← b,← e,← integral_sub a c]
  simp_rw [← sub_mul]
  let f := fun u => exitKernel d u * X u
  have eq : f = (Ioc d (16*d)).indicator f := by
    funext u
    by_cases h : u ∈ Ioc d (16*d)
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    simp only [mem_Ioc,not_and_or,not_lt,not_le] at h
    simp [f,(exit_bounds hd u).2.2 (h.imp_right le_of_lt)]
  change (∫ u in Ioi (0:ℝ), f u) = ∫ u in Ioc d (16*d), f u
  conv_lhs => rw [eq,setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (show Ioc d (16*d) ⊆ Ioi 0 from fun _ h => hd.trans h.1)]

theorem exit_error (x : Integrable (sheet X) future) (y : Integrable (sheet Y) future)
    (hd : 0 < d) (P : Ladder) (n : ℕ) (lo : P.width (n+1) = d) (hi : P.width n = 2*d) :
    P.shell (mismatch X Y) n ≤
      ∫ u in Ioc d (16*d), exitKernel d u * unmatched X Y u := by
  rw [← exit_integral (unmatched_integrable x y) hd]
  have b : P.shell (mismatch X Y) n ≤ P.released (unmatched X Y) n := by
    apply Finset.sum_le_sum
    intro i _
    exact (unmatched_charge x y (limits (P.pos _).le i).1 (P.pos _)).1
  rw [P.release_eq,Ladder.root,Ladder.root,lo,hi] at b
  exact b

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.exit_integral
