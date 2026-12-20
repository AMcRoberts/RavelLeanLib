import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseCut

/-! # A signed subset of arbitrarily small test weight at every loss of tightness -/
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

def Bite (g : GaugeGroup) (slope : ℝ) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (ε δ : ℝ) (K N p : ℕ) :=
  ∃ S : Finset (Sites g slope N p d),
    (∀ x ∈ S, (K:ℝ) < ‖entry g slope a N p x‖ ∧ Recut.testWeights g slope t N p x ≠ 0) ∧
    (∑ x ∈ S, ‖Recut.testWeights g slope t N p x‖) ≤ δ ∧
    ε < ‖∑ x ∈ S, contribution g slope a t N p x‖

theorem atoms (g : GaugeGroup) (slope : ℝ) (hd : 0 < d) (t : WilsonFamily.SeparatedTest d)
    {δ : ℝ} (dp : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ p x, ‖Recut.testWeights g slope t N p x‖ ≤ δ/2 := by
  obtain ⟨B,_,b⟩ := Recut.test_bounded t
  have far : Tendsto (fun N : ℕ => (N:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun N : ℕ => ((N:ℝ)+2)⁻¹^(4*d)*B) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,zero_pow (by positivity : 4*d ≠ 0),zero_mul] using
      (far.inv_tendsto_atTop.pow (4*d)).mul_const B
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos dp))] with N h p x
  have mesh : (family g slope).mesh N = ((N:ℝ)+2)⁻¹ := by
    change ((↑(N+2 : ℕ) : ℝ))⁻¹ = _
    push_cast
    rfl
  rw [Recut.testWeights,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    mesh,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (b _) (by positivity)).trans h.le

theorem extract {a : Letters d} {t : WilsonFamily.SeparatedTest d} {ε δ : ℝ}
    (ep : 0 < ε) (dp : 0 < δ)
    (tiny : ∀ x, ‖Recut.testWeights g slope t N p x‖ ≤ δ/2)
    (high : 2*ε/δ ≤ K) (bad : ε < tailMass g slope a t K N p) :
    Bite g slope a t (ε/4) δ K N p := by
  classical
  let S := Finset.univ.filter fun x : Sites g slope N p d =>
    (K:ℝ) < ‖entry g slope a N p x‖ ∧ Recut.testWeights g slope t N p x ≠ 0
  have eq : tailMass g slope a t K N p = ∑ x ∈ S, ‖contribution g slope a t N p x‖ := by
    unfold S
    rw [tailMass,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : Recut.testWeights g slope t N p x = 0
    · simp [contribution,h]
    simp [h]
  rw [eq] at bad
  have cost (x) (hx : x ∈ S) : 2*ε/δ * ‖Recut.testWeights g slope t N p x‖ ≤
      ‖contribution g slope a t N p x‖ := by
    rw [contribution,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (high.trans (Finset.mem_filter.mp hx).2.1.le) (norm_nonneg _)
  obtain ⟨T,sub,sz,pay⟩ := small_piece S _ _ ep dp (fun _ => norm_nonneg _) tiny cost bad
  exact ⟨T,fun _ h => (Finset.mem_filter.mp (sub h)).2,sz,pay⟩

theorem subset_bound (g : GaugeGroup) (slope : ℝ) (a : Letters d) (t : WilsonFamily.SeparatedTest d)
    (K N p : ℕ) (S : Finset (Sites g slope N p d)) :
    ‖∑ x ∈ S, contribution g slope a t N p x‖ ≤
      K * (∑ x ∈ S, ‖Recut.testWeights g slope t N p x‖) + tailMass g slope a t K N p := by
  let f := fun x : Sites g slope N p d => if (K:ℝ) < ‖entry g slope a N p x‖ then
    ‖contribution g slope a t N p x‖ else 0
  have inc : (∑ x ∈ S, f x) ≤ tailMass g slope a t K N p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro x _ _
    unfold f
    split <;> positivity
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add le_rfl inc))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold f
  split
  · exact le_add_of_nonneg_left (by positivity)
  · next h =>
    rw [add_zero,contribution,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg _)

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
