import Foundations.Substitutions.WilsonTick.RavelCloverNativeWidthDual

/-! # One mesh selected before volume order for all test coordinates -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal

abbrev Tables := ℕ → ℕ → ℕ → ℕ → ℕ → ℝ

def ResponseLimit (m o : ℕ → ℕ) (W : Tables) :=
  ∃ row : ℕ → ℕ → StrongDual ℝ Test, ∃ result : ℕ → StrongDual ℝ Test,
    ∀ i f, (∀ᶠ a in atTop, Tendsto
      (fun k => tested (m k) (W (m k) (o a) i) f) atTop (𝓝 (row (o a) i f))) ∧
      Tendsto (fun a => row (o a) i f) atTop (𝓝 (result i f))

abbrev Catalogue := ∀ B : ℕ, ℕ → Responses (B:ℝ)

def record (W : Tables) (N p : ℕ) : Catalogue :=
  fun B i => coordinate N (W N p i) (Nat.cast_nonneg B)

theorem catalogue_selection (W : Tables) (m : ℕ → ℕ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ row : ℕ → Catalogue,
      (∀ p B i, Tendsto (fun k => record W (m (r k)) p B i)
        atTop (𝓝 (row p B i))) := by
  obtain ⟨row,r,hr,lim⟩ := CompactSpace.tendsto_subseq (fun k => record W (m k))
  refine ⟨r,hr,row,fun p B i => ?_⟩
  have cont : Continuous (fun v : ℕ → Catalogue => v p B i) := by fun_prop
  exact cont.continuousAt.tendsto.comp lim

theorem volume_selection (row : ℕ → Catalogue) (o : ℕ → ℕ) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ v : Catalogue,
      ∀ B i, Tendsto (fun a => row (o (q a)) B i) atTop (𝓝 (v B i)) := by
  obtain ⟨v,q,hq,lim⟩ := CompactSpace.tendsto_subseq (fun a => row (o a))
  refine ⟨q,hq,v,fun B i => ?_⟩
  have cont : Continuous (fun t : Catalogue => t B i) := by fun_prop
  exact cont.continuousAt.tendsto.comp lim

theorem recover_tests {m o : ℕ → ℕ} {row : ℕ → Catalogue} {v : Catalogue}
    (W : Tables)
    (mesh : ∀ p B i, Tendsto (fun k => record W (m k) p B i) atTop (𝓝 (row p B i)))
    (vol : ∀ B i, Tendsto (fun a => row (o a) B i) atTop (𝓝 (v B i)))
    (bounded : ∃ B : ℕ, ∀ᶠ a in nested, ∀ i,
      ControlledGrid (m a.2) (W (m a.2) (o a.1) i) B) : ResponseLimit m o W := by
  obtain ⟨B,b⟩ := bounded
  rw [eventually_curry_iff] at b
  refine ⟨fun p i => WeakDual.toStrongDual (row p B i).val,
    fun i => WeakDual.toStrongDual (v B i).val,fun i f => ⟨?_,evaluate (vol B i) f⟩⟩
  filter_upwards [b] with a good
  refine (evaluate (mesh (o a) B i) f).congr' ?_
  filter_upwards [good] with k ok
  exact coord_eq (Nat.cast_nonneg B) (ok i) f

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
