import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVClockCost

/-! # Full relative matching on arbitrary physical windows after Wilson refinement -/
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

def Fits (X Y : ℝ → ℝ) (r ε : ℝ) :=
  ∀ t d : ℝ, r ≤ t → 0 < d → t+8*d ≤ traceRadius →
    ∀ T : Tree, T.total (mismatch X Y) t d ≤ ε*price t d

theorem fits_eventually (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) {r ε : ℝ} (rp : 0 < r) (ep : 0 < ε) :
    ∀ᶠ a in nested, Fits (finiteRead g slope m o a) G r ε := by
  obtain ⟨y,ix,_⟩ := sheet_convergence hg hs L
  have b : traceRadius ≤ 1/2 := by
    rw [traceRadius,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  filter_upwards [ix,physical_uniform hg hs L R (lt_min rp ep)] with a x h t d rt dp fit T
  apply invoice x y (rp.le.trans rt) dp _ T
  intro u hu
  have low := rt.trans hu.1.le
  have hi := hu.2.le.trans fit
  have mem : u ∈ Ioc (0:ℝ) (((o a.1:ℝ)+1)/2) :=
    ⟨rp.trans_le low,by linarith [Nat.cast_nonneg (α := ℝ) (o a.1)]⟩
  rw [finiteRead,grid,inside,indicator_of_mem mem]
  exact (h _ ⟨(min_le_left _ _).trans low,hi⟩).le.trans (min_le_right _ _)

def rawExtract (X : ℝ → ℝ) (s : ℝ) :=
  zoomWeight s * (difference (inserted X) (s^2/8) 8 s / (s^2/8)^8)

theorem raw_price {r ε : ℝ} (ep : 0 ≤ ε) (fit : Fits X Y r ε)
    (sp : 0 < s) (lo : r ≤ s) (hi : s+s^2 ≤ traceRadius) :
    |rawExtract X s - rawExtract Y s| ≤ ε := by
  have sl := (le_add_of_nonneg_right (sq_nonneg s)).trans hi
  have wp := zoomWeight_pos sp (sl.trans_lt radius_lt)
  have w : zoomWeight s ≤ 1 := by
    apply (zoomWeight_mono sp sl le_rfl).trans
    rw [zoomWeight,Real.log_inv,traceRadius,Real.log_exp,neg_neg,one_pow,mul_one]
    exact pow_le_one₀ radius_pos.le radius_lt.le
  let d := s^2/8
  have dp : 0 < d := by unfold d; positivity
  have b : price s d ≤ d^8 := by
    have q := (cooled_bounds dp.le 0).2
    simp only [cooled,abs_zero,add_zero,mul_one] at q
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ (1-Real.exp (-d))^8)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp.le))).trans
      (pow_le_pow_left₀ (sub_nonneg.mpr q) (by linarith [Real.add_one_le_exp (-d)] : 1-Real.exp (-d) ≤ d) 8)
  have e := fit s d lo dp (by unfold d; linarith) .stop
  change mismatch X Y s d ≤ _ at e
  rw [rawExtract,rawExtract,← mul_sub,← sub_div,abs_mul,abs_of_pos wp,abs_div,
    abs_of_pos (pow_pos dp 8)]
  apply (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) (pow_pos dp 8).le) w).trans
  exact (div_le_iff₀ (pow_pos dp 8)).mpr (e.trans (mul_le_mul_of_nonneg_left b ep))

theorem raw_limit (hg : g.IsSimple) (hs : 0 < slope) (L : Joint g slope m o F G)
    (R : CloverSplit.Represents G ρ) :
    Tendsto (fun s => zoomWeight s * G s - rawExtract G s) (𝓝[>] 0) (𝓝 0) := by
  refine (extraction_limit hg hs L R).congr' ?_
  have h := critical_energy hg hs L R
  obtain ⟨cut,hn,rest⟩ := R
  filter_upwards [self_mem_nhdsWithin] with s sp
  have dp : 0 ≤ s^2/8 := by positivity
  have t : 0 ≤ s := (show 0 < s from sp).le
  rw [rawExtract,extract,physical_norm h ⟨cut,hn,rest⟩ hn t dp,cancellation_norm h hn t dp 4]

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.raw_limit
