import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVCascade

/-! # Simultaneous matching across all levels and placements of any refinement ladder -/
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

namespace Ladder
variable (P : Ladder)

theorem shell_nn {v : ℝ → ℝ → ℝ} (h : ∀ a b : ℝ, 0 ≤ a → 0 < b → 0 ≤ v a b)
    (n : ℕ) : 0 ≤ P.shell v n :=
  Finset.sum_nonneg fun i _ => h _ _ (limits (P.pos _).le i).1 (P.pos _)

theorem release_positive (x : Integrable (sheet X) future)
    (positive : ∀ u, 0 < u → 0 ≤ X u) :
    HasSum (P.released X) (P.root X 0) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr (P.release_total x)
  apply P.shell_nn
  intro a b ha hb
  rw [← (placed_integral x ha hb.le).2]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u up
  exact mul_nonneg (placedKernel_nonnegative hb.le _ _) (positive u up)

theorem absolute_cost (x : Integrable (sheet X) future) (y : Integrable (sheet Y) future) :
    Summable (P.shell (mismatch X Y)) ∧
      (∑' n, P.shell (mismatch X Y) n) ≤ sourceError X Y := by
  have h := P.release_positive (unmatched_integrable x y) (fun u _ => abs_nonneg _)
  have bound (n) : P.shell (mismatch X Y) n ≤ P.released (unmatched X Y) n := by
    apply Finset.sum_le_sum
    intro i _
    exact (unmatched_charge x y (limits (P.pos _).le i).1 (P.pos _)).1
  have lim := Summable.of_nonneg_of_le
    (P.shell_nn (fun _ _ _ _ => abs_nonneg _)) bound h.summable
  refine ⟨lim,(lim.tsum_le_tsum bound h.summable).trans ?_⟩
  rw [h.tsum_eq]
  exact (unmatched_charge x y le_rfl (P.pos 0)).2

theorem full_match (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in nested, ∀ Q : Ladder,
      Summable (Q.shell (mismatch (finiteRead g slope m o a) G)) ∧
      (∑' n, Q.shell (mismatch (finiteRead g slope m o a) G) n) < ε := by
  obtain ⟨y,ix,lim⟩ := sheet_convergence hg hs L
  filter_upwards [ix,lim.eventually (gt_mem_nhds ep)] with a x small Q
  obtain ⟨summ,bd⟩ := Q.absolute_cost x y
  exact ⟨summ,bd.trans_lt small⟩

theorem source_balance (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    ∃ h : Integrable inverseMass ρ, ∃ hn : ρ (Iio 0) = 0,
      HasSum (P.released G) (‖cancel hn (P.pos 0).le (source h) 4‖^2) := by
  have h := critical_energy hg hs L R
  have hn : ρ (Iio 0) = 0 := by obtain ⟨_,a,_⟩ := R; exact a
  have z : damp hn (div_nonneg (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 2)) (source h) =
      source h := by
    apply Lp.ext
    filter_upwards [damp_ae hn (div_nonneg (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 2))
      (source h)] with E e
    rw [e]
    simp [cooled]
  have v := P.release_positive (sheet_convergence hg hs L).1
    (fun _ up => (limit_order L hs up le_rfl).1)
  unfold root at v
  rw [physical_norm h R hn le_rfl (P.pos 0).le,z] at v
  exact ⟨h,hn,v⟩

end Ladder

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Ladder.full_match
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Ladder.source_balance
