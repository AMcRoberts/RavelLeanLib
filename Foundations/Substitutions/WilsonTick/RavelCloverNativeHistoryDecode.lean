import Foundations.Substitutions.WilsonTick.RavelCloverNativeHistoryLimit

/-! # Recovering unbounded observations and detecting escape of their squared norms -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace History
open CloverSplit (nested nested_mesh nested_volume)

structure Records (ν : Law) (G : ℕ → ℕ → ℝ) (N : ℕ) : Prop where
  finite : ∀ i < N, 0 < slack ν i
  read : ∀ i < N, ∀ j < N, decode ν i j = G i j

theorem observation_records {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → C(Ω,ℝ)) (N : ℕ) :
    Records (observation μ F N) (gram μ F) N := by
  refine ⟨fun i hi => ?_,fun i hi j hj => exact_decode μ F hi hj⟩
  rw [exact_slack μ F hi]
  exact sq_pos_of_pos (amp_pos μ F i)

theorem Records.balance {ν : Law} {G : ℕ → ℕ → ℝ} {N i : ℕ}
    (h : Records ν G N) (hi : i < N) :
    slack ν i * (1 + G i i) = budget i := by
  have p := h.finite i hi
  rw [← h.read i hi i hi,decode,← sq,Real.sq_sqrt p.le,mul_add,mul_one,
    mul_div_cancel₀ _ p.ne',slack,sub_add_cancel]

variable {ι : Type} {l : Filter ι} [l.NeBot]
    {A : ι → Law} {ν : Law} {G : ι → ℕ → ℕ → ℝ} {N : ι → ℕ}
    (data : ∀ a, Records (A a) (G a) (N a)) (grow : Tendsto N l atTop)
    (lim : Tendsto A l (𝓝 ν))
include data grow lim

theorem margin_nn (i : ℕ) : 0 ≤ slack ν i := by
  apply ge_of_tendsto (slack_limit lim i)
  filter_upwards [grow.eventually_gt_atTop i] with a h
  exact ((data a).finite i h).le

theorem margin_pos {i : ℕ} {B : ℝ} (bd : ∀ᶠ a in l, G a i i ≤ B) :
    0 < slack ν i := by
  have low : budget i ≤ slack ν i * (1+B) := by
    apply ge_of_tendsto ((slack_limit lim i).mul_const (1+B))
    filter_upwards [grow.eventually_gt_atTop i,bd] with a h b
    rw [← (data a).balance h]
    exact mul_le_mul_of_nonneg_left (by linarith) ((data a).finite i h).le
  exact lt_of_le_of_ne (margin_nn data grow lim i)
    (fun z => by rw [← z,zero_mul] at low; exact (budget_pos i).not_ge low)

omit [l.NeBot] in
theorem escape {i : ℕ} (h : slack ν i = 0) :
    Tendsto (fun a => G a i i) l atTop := by
  apply tendsto_atTop.mpr
  intro b
  have s := (slack_limit lim i).mul_const (1+b)
  rw [h,zero_mul] at s
  filter_upwards [grow.eventually_gt_atTop i,s.eventually (gt_mem_nhds (budget_pos i))]
    with a hi small
  rw [← (data a).balance hi] at small
  exact (lt_of_add_lt_add_left (lt_of_mul_lt_mul_left small ((data a).finite i hi).le)).le

omit [l.NeBot] in
theorem recover {i j : ℕ} (hi : 0 < slack ν i) (hj : 0 < slack ν j) :
    Tendsto (fun a => G a i j) l (𝓝 (decode ν i j)) := by
  refine (decode_limit lim hi hj).congr' ?_
  filter_upwards [grow.eventually_gt_atTop i,grow.eventually_gt_atTop j] with a h k
  exact (data a).read i h j k

theorem diag_alternative (i : ℕ) :
    (0 < slack ν i ∧ Tendsto (fun a => G a i i) l (𝓝 (decode ν i i))) ∨
    (slack ν i = 0 ∧ Tendsto (fun a => G a i i) l atTop) := by
  rcases (margin_nn data grow lim i).eq_or_lt with z|p
  · exact .inr ⟨z.symm,escape data grow lim z.symm⟩
  · exact .inl ⟨p,recover data grow lim p p⟩

end History

end
end Foundations.Substitutions.WilsonTick.CloverNative
