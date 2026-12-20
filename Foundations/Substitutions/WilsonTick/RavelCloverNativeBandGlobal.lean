import Foundations.Substitutions.WilsonTick.RavelCloverNativeBandLocal

/-! # A single measurable density from compatible local Wilson products -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}


theorem glue {F : ℕ → Points d → ℂ} {ι : Type}
    (tests : ι → WilsonFamily.SeparatedTest d) (A : ι → Patch d)
    (h : ∀ i, LocalRead F (tests i) (A i)) :
    ∃ G : Points d → ℂ, Measurable G ∧ ∀ i,
      (fun x => tests i x * G x) =ᵐ[volume] A i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl a => exact ⟨0,measurable_const,fun i => isEmptyElim i⟩
  | inr a =>
    let V := fun i => {x | tests i x ≠ 0}
    have op (i) : IsOpen (V i) := isOpen_ne_fun (tests i).continuous continuous_const
    obtain ⟨s,cover⟩ := (HereditarilyLindelofSpace.isLindelof (⋃ i, V i)).indexed_countable_subcover
      V op (Subset.refl _)
    let E := fun n => V (s n)
    let T := disjointed E
    let U (n : ℕ) := (T n).indicator (fun x => A (s n) x / tests (s n) x)
    let G := fun x => ∑' n, U n x
    have meas (n : ℕ) : Measurable (U n) :=
      ((Lp.stronglyMeasurable (A (s n))).measurable.div (tests (s n)).continuous.measurable).indicator
        (MeasurableSet.disjointed (fun j => (op (s j)).measurableSet) n)
    refine ⟨G,Measurable.tsum meas,fun i => ?_⟩
    have all : ∀ᵐ x ∂volume, ∀ n, tests i x * A (s n) x = tests (s n) x * A i x :=
      ae_all_iff.mpr fun n => patch_eq (h i) (h (s n))
    filter_upwards [all,outside_patch (h i)] with x hx out
    by_cases z : tests i x = 0
    · rw [out z,z,zero_mul]
    have e : x ∈ ⋃ n, T n := by
      rw [show T = disjointed E from rfl,iUnion_disjointed]
      exact cover (mem_iUnion.mpr ⟨i,z⟩)
    obtain ⟨n,hn⟩ := mem_iUnion.mp e
    have nz : tests (s n) x ≠ 0 := disjointed_subset E n hn
    have point : G x = A (s n) x / tests (s n) x := by
      unfold G
      rw [tsum_eq_single n,show U n x = _ from Set.indicator_of_mem hn _]
      intro j hj
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_disjointed E hj).symm hn) _
    rw [point,← mul_div_assoc, hx n,mul_div_cancel_left₀ _ nz]

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
