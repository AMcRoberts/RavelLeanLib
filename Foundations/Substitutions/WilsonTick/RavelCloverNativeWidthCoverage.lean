import Foundations.Substitutions.WilsonTick.RavelCloverNativeMacroLaw

/-! # Coverage in physical width at both Wilson limits -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open CloverSplit (nested nested_volume nested_mesh)
open scoped ENNReal


theorem eventually_measure {E : ℕ → Set ℝ} {b : ℝ≥0∞}
    (h : b < volume {x | ∀ᶠ j in atTop, x ∈ E j}) :
    ∀ᶠ j in atTop, b < volume (E j) := by
  let T (i : ℕ) := {x | ∀ j ≥ i, x ∈ E j}
  have inc : Monotone T := fun i j hij x hx k hk => hx k (hij.trans hk)
  have eq : {x | ∀ᶠ j in atTop, x ∈ E j} = ⋃ i, T i := by
    ext x
    simp only [Set.mem_ofPred_eq,eventually_atTop,mem_iUnion,T]
  rw [eq] at h
  filter_upwards [(tendsto_measure_iUnion_atTop (μ := volume) inc).eventually
    (lt_mem_nhds h)] with i hi
  exact lt_of_lt_of_le hi (measure_mono (show T i ⊆ E i from fun _ hx => hx i le_rfl))

theorem uniform_widths {P : ℕ × ℕ → ℕ → ℝ → Prop}
    (inc : ∀ a i j, i ≤ j → ∀ x, P a i x → P a j x)
    (each : ∀ x ∈ Ioo (0:ℝ) 1, ∃ i, ∀ᶠ a in nested, P a i x) :
    ∃ i, ∀ᶠ a in nested, ENNReal.ofReal (3/4) <
      volume {x ∈ Ioo (0:ℝ) 1 | P a i x} := by
  let E (a : ℕ × ℕ) (i : ℕ) := {x ∈ Ioo (0:ℝ) 1 | P a i x}
  let T (i : ℕ) := {x | ∀ᶠ a in nested, x ∈ E a i}
  have mono : Monotone T := by
    intro i j hij x hx
    change ∀ᶠ a in nested, x ∈ E a i at hx
    change ∀ᶠ a in nested, x ∈ E a j
    exact hx.mono (fun a h => ⟨h.1,inc a i j hij x h.2⟩)
  have cov : Ioo (0:ℝ) 1 ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨i,h⟩ := each x hx
    exact mem_iUnion.mpr ⟨i,h.mono fun _ h => ⟨hx,h⟩⟩
  have full : ENNReal.ofReal (3/4) < volume (⋃ i, T i) := by
    refine lt_of_lt_of_le ?_ (measure_mono cov)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  obtain ⟨i,hi⟩ := ((tendsto_measure_iUnion_atTop (μ := volume) mono).eventually
    (lt_mem_nhds full)).exists
  refine ⟨i,?_⟩
  let U (p : ℕ) := {x | ∀ᶠ j in atTop, x ∈ E (p,j) i}
  have h : ENNReal.ofReal (3/4) < volume {x | ∀ᶠ p in atTop, x ∈ U p} := by
    have e : T i = {x | ∀ᶠ p in atTop, x ∈ U p} := by
      ext x
      exact eventually_curry_iff
    rw [← e]
    exact hi
  rw [eventually_curry_iff]
  filter_upwards [eventually_measure (E := U) h] with p hp
  exact eventually_measure (E := fun j => E (p,j) i) hp

theorem common_width {S : Set ℝ} (meas : MeasurableSet S) (sub : S ⊆ Ioo (0:ℝ) 1)
    (mass : ENNReal.ofReal (3/4) < volume S) {δ : ℝ} (lo : 0 ≤ δ) (hi : δ ≤ 1/4) :
    ∃ x ∈ S, x+δ ∈ S := by
  let T := (fun x => x+δ) ⁻¹' S
  have eq : volume T = volume S := measure_preimage_add_right volume δ S
  have mt : MeasurableSet T := meas.preimage (measurable_id.add_const _)
  have top : S ∪ T ⊆ Ioo (-(1/4):ℝ) 1 := by
    intro x hx
    rcases hx with h|h
    · obtain ⟨a,b⟩ := sub h
      exact ⟨by linarith,b⟩
    · obtain ⟨a,b⟩ := sub (show x+δ ∈ S from h)
      exact ⟨by linarith,by linarith⟩
  by_contra! miss
  have dis : Disjoint S T := Set.disjoint_left.mpr fun _ a b => miss _ a b
  have m := measure_mono (μ := volume) top
  rw [measure_union dis mt,eq,Real.volume_Ioo] at m
  have e := lt_of_lt_of_le (ENNReal.add_lt_add mass mass) m
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at e
  exact e.not_ge (ENNReal.ofReal_le_ofReal (by norm_num))

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
