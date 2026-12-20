import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSharpCost

/-! # The Wilson limits precede the small-radius limit -/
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

theorem fixed_grid (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :
    UVRead (atTime g slope N p) 0 := by
  let D := (N:ℝ)+2
  have dp : 0 < D := by unfold D; positivity
  have h := weight_zero.mul_const (read g slope N p 1)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0:ℝ)<2) dp)] with s hs
  have e : oddScale s N = 0 := by
    apply Nat.floor_eq_zero.mpr
    change s*D/2 < 1
    linarith only [(lt_div_iff₀ dp).mp hs.2]
  simp only [atTime,oddAddress,e,mul_zero,zero_add]

theorem uniform_forces_zero {G : ℝ → ℝ}
    (uniform : ∀ ε > (0:ℝ), ∃ N p : ℕ, ∀ᶠ s in 𝓝[>] (0:ℝ),
      |zoomWeight s * (atTime g slope N p s-G s)| < ε) : UVRead G 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨N,p,h⟩ := uniform _ (half_pos ep)
  filter_upwards [h,Metric.tendsto_nhds.mp (fixed_grid g slope N p) _ (half_pos ep)]
    with s d a
  rw [Real.dist_eq,sub_zero] at a ⊢
  rw [mul_sub] at d
  exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp d).1,(abs_lt.mp d).2,
    (abs_lt.mp a).1,(abs_lt.mp a).2])

theorem price_exact (T : Tree) (ht : 0 ≤ t) (hd : 0 < d) :
    T.total price t d = price t d := by
  induction T generalizing t d with
  | stop => rfl
  | branch k kp sub ih =>
    have dp : 0 < d/k := by positivity
    rw [Tree.total]
    have eq := split (inserted (fun _ => 1)) (d/k) k 8 t
    rw [mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),unit_difference ht hd.le] at eq
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq.symm
    have p := add_nonneg ht (limits dp.le i).1
    rw [ih i p dp,unit_difference p dp.le]
    rfl

theorem Tree.scale (T : Tree) (v : ℝ → ℝ → ℝ) (c t d : ℝ) :
    T.total (fun a b => c*v a b) t d = c*T.total v t d := by
  induction T generalizing t d with
  | stop => rfl
  | branch k kp sub ih =>
    rw [Tree.total,Tree.total,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ih i _ _

theorem invoice (x : Integrable (sheet X) future) (y : Integrable (sheet Y) future)
    (ht : 0 ≤ t) (hd : 0 < d) {ε : ℝ}
    (matchOn : ∀ u ∈ Ioo t (t+8*d), |X u-Y u| ≤ ε) (T : Tree) :
    T.total (mismatch X Y) t d ≤ ε*price t d := by
  rw [← price_exact T ht hd,← T.scale]
  apply T.dominate ht hd
  intro a b lo pos hi
  have p := ht.trans lo
  have h := (local_read_bounds (unmatched_integrable x y) p pos
    (a := 0) (b := ε) (fun u hu =>
      ⟨abs_nonneg _,matchOn u ⟨lo.trans_lt hu.1,hu.2.trans_le hi⟩⟩)).2
  exact (unmatched_charge x y p pos).1.trans ((div_le_iff₀ (price_pos a pos)).mp h)

end Recut

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.Recut.invoice
