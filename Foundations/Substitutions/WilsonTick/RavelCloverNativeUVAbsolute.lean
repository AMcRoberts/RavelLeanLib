import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVTree

/-! # All-stage absolute variation with unit cost, independently of the tree -/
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

def mismatch (X Y : ℝ → ℝ) (t d : ℝ) :=
  |difference (inserted X) d 8 t - difference (inserted Y) d 8 t|

def unmatched (X Y : ℝ → ℝ) (t : ℝ) := |X t-Y t|

theorem unmatched_eq (X Y : ℝ → ℝ) (u : ℝ) :
    sheet (unmatched X Y) u = |sheet X u-sheet Y u| := by
  simp only [sheet,unmatched,← mul_sub,abs_mul,abs_of_nonneg (stencil_nn _ _)]

theorem unmatched_integrable (x : Integrable (sheet X) future)
    (y : Integrable (sheet Y) future) : Integrable (sheet (unmatched X Y)) future :=
  (x.sub y).abs.congr (Eventually.of_forall fun u => (unmatched_eq X Y u).symm)

theorem unmatched_charge (x : Integrable (sheet X) future)
    (y : Integrable (sheet Y) future) (ht : 0 ≤ t) (hd : 0 < d) :
    mismatch X Y t d ≤ difference (inserted (unmatched X Y)) d 8 t ∧
    difference (inserted (unmatched X Y)) d 8 t ≤ sourceError X Y := by
  obtain ⟨a,b⟩ := placed_integral x ht hd.le
  obtain ⟨c,e⟩ := placed_integral y ht hd.le
  obtain ⟨i,j⟩ := placed_integral (unmatched_integrable x y) ht hd.le
  rw [mismatch,← b,← e,← j,← integral_sub a c]
  constructor
  · rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans_eq
    apply integral_congr_ae
    filter_upwards with u
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (placedKernel_nonnegative hd.le t u)]
    rfl
  apply integral_mono i (x.sub y).abs
  intro u
  change _ ≤ |sheet X u - sheet Y u|
  rw [← unmatched_eq,sheet]
  exact mul_le_mul_of_nonneg_right ((kernel_cap hd t u).trans (stencil_le ht u)) (abs_nonneg _)

theorem tree_cost (x : Integrable (sheet X) future)
    (y : Integrable (sheet Y) future) (ht : 0 ≤ t) (hd : 0 < d) (T : Tree) :
    T.total (mismatch X Y) t d ≤ sourceError X Y :=
  (T.uniform_cost ht hd (f := inserted (unmatched X Y))
    (fun _ _ lo dp _ => (unmatched_charge x y (ht.trans lo) dp).1)).trans
    (unmatched_charge x y ht hd).2

theorem simultaneous_match (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in nested, ∀ T : Tree, ∀ t d : ℝ, 0 ≤ t → 0 < d →
      T.total (mismatch (finiteRead g slope m o a) G) t d < ε := by
  obtain ⟨y,ix,lim⟩ := sheet_convergence hg hs L
  filter_upwards [ix,lim.eventually (gt_mem_nhds ep)] with a x small T t d ht hd
  exact (tree_cost x y ht hd T).trans_lt small

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.simultaneous_match
