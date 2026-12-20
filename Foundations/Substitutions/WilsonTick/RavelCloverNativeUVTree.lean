import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSubdivision

/-! # Adaptive subdivision of a common physical interval -/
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

inductive Tree where
  | stop
  | branch (k : ℕ) (positive : 0 < k) (subtree : Choices 8 k → Tree)

def Tree.total (v : ℝ → ℝ → ℝ) : Tree → ℝ → ℝ → ℝ
  | .stop, t, d => v t d
  | .branch k _ sub, t, d =>
      ∑ w, Tree.total v (sub w) (t+shift (d/k) w) (d/k)

theorem Tree.exact (T : Tree) (f : ℝ → ℝ) (t d : ℝ) :
    T.total (fun a b => difference f b 8 a) t d = difference f d 8 t := by
  induction T generalizing t d with
  | stop => rfl
  | branch k kp sub ih =>
    rw [Tree.total]
    simp_rw [ih]
    have e := split f (d/k) k 8 t
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at e
    exact e.symm

theorem Tree.dominate (T : Tree) (ht : 0 ≤ t) (hd : 0 < d)
    {v w : ℝ → ℝ → ℝ}
    (pay : ∀ a b : ℝ, t ≤ a → 0 < b → a+8*b ≤ t+8*d → v a b ≤ w a b) :
    T.total v t d ≤ T.total w t d := by
  induction T generalizing t d with
  | stop => exact pay _ _ le_rfl hd le_rfl
  | branch k kp sub ih =>
    have dp : 0 < d/k := by positivity
    rw [Tree.total,Tree.total]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨lo,hi⟩ := limits dp.le i
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)] at hi
    push_cast at hi
    apply ih i (add_nonneg ht lo) dp
    intro a b low bp up
    exact pay a b (by linarith) bp (by linarith)

theorem Tree.uniform_cost (T : Tree) (ht : 0 ≤ t) (hd : 0 < d)
    {v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (pay : ∀ a b : ℝ, t ≤ a → 0 < b → a+8*b ≤ t+8*d → v a b ≤ difference f b 8 a) :
    T.total v t d ≤ difference f d 8 t :=
  (T.dominate ht hd (w := fun a b => difference f b 8 a) pay).trans_eq (T.exact f t d)

theorem outside_first {u : ℝ} (hd : 0 < d) (hu : u ≤ t+d) (j : ℕ) :
    difference (fun x => stencil x u) d j t = stencil t u := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [difference,ih hu,ih (show u ≤ t+d+d by linarith)]
    rw [show stencil (t+d) u = 0 by simp [stencil,max_eq_right (sub_nonpos.mpr hu)],sub_zero]

theorem kernel_cap (hd : 0 < d) (t u : ℝ) : placedKernel d t u ≤ stencil t u := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 ((u-t)/d))
  obtain ⟨kp,h⟩ := max_lt_iff.mp hk
  have base := (div_lt_iff₀ hd).mp h
  let z : Choices 8 k := fun _ => ⟨0,by exact_mod_cast kp⟩
  have eq := split (fun x => stencil x u) d k 8 t
  rw [outside_first (by positivity) (by linarith)] at eq
  rw [eq]
  have e := Finset.single_le_sum (f := fun i : Choices 8 k => placedKernel d (t+shift d i) u)
    (fun i _ => placedKernel_nonnegative hd.le _ _) (Finset.mem_univ z)
  simpa only [placedKernel,show shift d z = 0 by simp [shift,z],add_zero] using e

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.kernel_cap
