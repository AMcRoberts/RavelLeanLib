import Foundations.Substitutions.WilsonTick.RavelCloverNativeSparseMoment

/-! # Geometric cuts and their absolute contribution to a lattice sum -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open History
open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

variable {T : Family g slope} {i n : ℕ}


variable {N p b R d : ℕ} {s : ℝ}

/-- Placement uses only sites, time shifts and index assignments. -/
def CutAt (g : GaugeGroup) (slope : ℝ) (N p n b R : ℕ) (s : ℝ) (x : Sites g slope N p d) :=
  ∃ X : Placement g slope N p n, ∃ Y : Placement g slope N p b,
    X.valid R s ∧ Y.valid R s ∧ ∃ k : ℕ, ∃ σ : Fin d ≃ Fin ((1+n)+(1+b)),
      advance x k = join X.baseSites Y.baseSites ∘ σ

theorem cut_placement (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p d} (h : CutAt g slope N p n b R s x) :
    Placed g slope N p n b R s (moment g slope N p x) := by
  obtain ⟨X,Y,hx,hy,k,σ,eq⟩ := h
  refine ⟨X,Y,hx,hy,?_⟩
  rw [← moment_shift hz x k,eq,field_integral hz,field_integral hz]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with U
  exact Equiv.prod_comp σ (fun i => scale g slope N p *
    (cloverEnergy (join X.baseSites Y.baseSites i) U - sliceMean (law g slope N p)))

theorem sum_power {ι : Type*} [Fintype ι] (w z : ι → ℂ) {D : ℝ}
    {r : ℕ} (rp : 0 < r) (cap : ∀ i, w i ≠ 0 → ‖z i‖ ^ r ≤ D) :
    (∑ i, ‖w i * z i‖)^r ≤ (∑ i, ‖w i‖)^r * D := by
  classical
  let a := Finset.univ.filter (fun i => w i ≠ 0)
  by_cases h : a.Nonempty
  · obtain ⟨j,hj,hi⟩ := Finset.exists_max_image a (fun i => ‖z i‖) h
    have le : (∑ i, ‖w i * z i‖) ≤ (∑ i, ‖w i‖) * ‖z j‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i h'
      by_cases hw : w i = 0
      · simp [hw]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi i (Finset.mem_filter.mpr ⟨h',hw⟩)) (norm_nonneg _)
    refine (pow_le_pow_left₀ (by positivity) le r).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (cap j (Finset.mem_filter.mp hj).2) (by positivity)
  have zero (i) : w i = 0 := by
    by_contra b
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
  simp [zero,zero_pow rp.ne']

theorem sparse_zero {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {r : ℕ}
    (nn : ∀ i, 0 ≤ u i) (bd : ∀ᶠ i in l, u i ^ r ≤ v i)
    (lim : Tendsto v l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [bd,lim.eventually (gt_mem_nhds (pow_pos ep r))] with i b hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (nn i)]
  exact lt_of_not_ge (fun bad => hi.not_ge ((pow_le_pow_left₀ ep.le bad r).trans b))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
