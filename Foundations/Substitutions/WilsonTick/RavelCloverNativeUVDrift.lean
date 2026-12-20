import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVRatio

/-! # Quantitative transfer from raw correlations to the physical coefficient -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace UV
variable {G : ℝ → ℝ}

variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {ρ : Measure ℝ}

open CloverSplit (nested nested_limit nested_mesh)

variable {N p A B : ℕ → ℕ} {r : ℕ → ℝ}

theorem live_tick (run : Run g slope N p r) (ge : ∀ i, N i ≤ A i) :
    ∀ᶠ i in atTop, 1 ≤ oddScale (r i) (A i) := by
  filter_upwards [run.wide.eventually_ge_atTop 2] with i large
  have rp := (run.domain i).1
  have cmp : r i*((N i:ℝ)+2) ≤ r i*((A i:ℝ)+2) := by gcongr; exact ge i
  apply Nat.le_floor
  unfold resolution at large
  push_cast
  linarith only [large,cmp]

def SameLeg (g : GaugeGroup) (slope : ℝ) (N p A B : ℕ → ℕ) (r : ℕ → ℝ) (K : ℝ) :=
  (∃ᶠ i in atTop, Drift g slope (N i) (p i) (A i) (p i) (r i) K) ∨
  (∃ᶠ i in atTop, Drift g slope (A i) (p i) (A i) (B i) (r i) K)

theorem force (hg : g.IsSimple) (hs : 0 < slope) (run : Run g slope N p r)
    (ge : ∀ i, N i ≤ A i) (fine : Finer g slope G r A B)
    {K : ℝ} (kp : 0 ≤ K) {b : ℝ} (lim : UVRead G b) (small : K^2*b < 1) :
    ∀ᶠ i in atTop, Drift g slope (N i) (p i) (A i) (p i) (r i) K ∨
      Drift g slope (A i) (p i) (A i) (B i) (r i) K := by
  have z : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨run.small,Eventually.of_forall fun i => (run.domain i).1⟩
  unfold UVRead at lim
  have base : Tendsto (fun i => blowup G 1 (r i)) atTop (𝓝 b) :=
    (lim.comp z).congr fun i => by simp only [blowup,one_mul,Function.comp_apply]
  have l := (fine_error run fine (le_refl (1:ℝ))).add base
  rw [zero_add] at l
  have final : Tendsto (fun i => signal g slope (A i) (B i) (r i)) atTop (𝓝 b) := by
    refine l.congr fun i => ?_
    simp only [sub_add_cancel,profile,mul_one,signal,atTime]
  have top := tendsto_atTop_mono ge run.fine
  filter_upwards [(final.const_mul (K^2)).eventually_lt run.peak small,
    run.fine.eventually (regular_grid hg hs),top.eventually (regular_grid hg hs),
    live_tick run (A := N) (fun _ => le_rfl),live_tick run ge] with i drop e f k k'
  apply split_drift (e (p i)) (f (p i)) (f (B i)) (run.domain i) kp
  rw [resolved _ _ _ _ k',resolved _ _ _ _ k]
  exact drop

theorem coefficient_floor (hg : g.IsSimple) (hs : 0 < slope) (run : Run g slope N p r)
    (ge : ∀ i, N i ≤ A i) (fine : Finer g slope G r A B)
    {K : ℝ} (kp : 0 < K) (bound : ¬ SameLeg g slope N p A B r K)
    {b : ℝ} (lim : UVRead G b) : 1/K^2 ≤ b := by
  rw [div_le_iff₀' (by positivity)]
  by_contra! small
  have e := force hg hs run ge fine kp.le lim small
  obtain ⟨no₁,no₂⟩ := not_or.mp bound
  obtain ⟨_,h,x,y⟩ := (e.and ((not_frequently.mp no₁).and (not_frequently.mp no₂))).exists
  exact h.elim x y

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
