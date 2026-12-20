import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVScaleCost

/-! # Simultaneous logarithmic control of all dyadic Wilson releases -/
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
def Dyadic (P : Ladder) :=
  ∀ n, P.width n = 2*P.width (n+1) ∧ 16*P.width (n+1) ≤ traceRadius

def weighted (P : Ladder) (X Y : ℝ → ℝ) (n : ℕ) :=
  clock (P.width (n+1))*P.shell (mismatch X Y) n

theorem scale_cost (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G) :
    ∃ K > (0:ℝ), ∀ᶠ a in nested, ∀ P : Ladder, P.Dyadic →
      ∀ n, clock (P.width (n+1))^2 * P.shell (mismatch (finiteRead g slope m o a) G) n ≤ K := by
  obtain ⟨C,cp,bound⟩ := contact_cap hg hs
  have fine := L.meshMono.tendsto_atTop.comp nested_mesh
  obtain ⟨y,ix,_⟩ := sheet_convergence hg hs L
  refine ⟨(C+1)/336,by linarith,?_⟩
  filter_upwards [ix,fine.eventually bound] with a x cap P dy n
  obtain ⟨hi,fit⟩ := dy n
  apply exit_price (P.pos _) fit x y _ P n rfl hi
  intro u hu
  have up := (P.pos _).trans hu.1
  have small := hu.2.trans fit
  have b : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have mem : u ∈ Ioc (0:ℝ) (((o a.1:ℝ)+1)/2) :=
    ⟨up,by linarith [Nat.cast_nonneg (α := ℝ) (o a.1)]⟩
  rw [finiteRead,grid,inside,indicator_of_mem mem]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (zoomWeight_pos up
    (small.trans_lt radius_lt)).le).trans
  rw [mul_add,abs_of_nonneg (limit_order L hs up le_rfl).1]
  exact add_le_add (cap _ _ ⟨up,small⟩) (limit_cap L up small hg hs)

theorem all_levels (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ a in nested, ∀ P : Ladder, P.Dyadic →
      let w := P.weighted (finiteRead g slope m o a) G
      Summable (fun n => w n ^2) ∧ (∑' n, w n ^2) < ε := by
  obtain ⟨K,kp,cap⟩ := scale_cost hg hs L
  filter_upwards [cap,full_match hg hs L (div_pos ep kp)] with a price bill P dy
  intro w
  let f := P.shell (mismatch (finiteRead g slope m o a) G)
  have b (n) : w n ^2 ≤ K*f n := by
    rw [show w n = clock (P.width (n+1))*f n from rfl,mul_pow,sq (f n),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (price P dy n)
      (P.shell_nn (fun _ _ _ _ => abs_nonneg _) n)
  have h : Summable f := (bill P).1
  have s := h.mul_left K
  have q := Summable.of_nonneg_of_le (fun n => sq_nonneg (w n)) b s
  refine ⟨q,(q.tsum_le_tsum b s).trans_lt ?_⟩
  rw [tsum_mul_left]
  exact (lt_div_iff₀' kp).mp (bill P).2

end Ladder

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.Ladder.all_levels
