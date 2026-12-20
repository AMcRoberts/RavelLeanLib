import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordLimit

/-! # A common spectral vector for all positive-time responses -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

open CloverSplit (nested nested_volume nested_mesh)
variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

open scoped InnerProductSpace

abbrev Times := Ioi (0 : ℝ)

theorem realize_response (cut : HasEnergyCutoffs ρ) (b : Times → ℝ)
    (bd : ∀ (ι : Type) [Fintype ι] (t : ι → Times) (v : ι → ℝ),
      (∑ i, v i * b (t i))^2 ≤ ‖∑ i, (v i : ℂ) • traceState cut (t i).property‖^2) :
    ∃ u : TraceSpace ρ, ‖u‖ ≤ 1 ∧ ∀ t : Times,
      ⟪u,traceState cut t.property⟫_ℝ = b t := by
  let A := Finsupp.linearCombination ℝ (fun t : Times => traceState cut t.property)
  let D := Finsupp.linearCombination ℝ b
  have hb (x : Times →₀ ℝ) : ‖D x‖ ≤ ‖A x‖ := by
    have h := bd x.support (fun i => i.val) (fun i => x i.val)
    simp only [Complex.coe_smul] at h
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Real.norm_eq_abs,sq_abs]
    simp only [A,D,Finsupp.linearCombination_apply,Finsupp.sum,smul_eq_mul]
    rw [← Finset.sum_coe_sort x.support,← Finset.sum_coe_sort x.support]
    exact h
  obtain ⟨S,hS⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have re (y : A.range) : A (S y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hS y)
  let f := (D.comp S).mkContinuous 1 (fun y => by
    change ‖D (S y)‖ ≤ 1 * ‖y.val‖
    exact (hb _).trans_eq (by rw [re,one_mul]))
  obtain ⟨L,hL,e⟩ := exists_extension_norm_eq A.range f
  have le : ‖L‖ ≤ 1 := by
    rw [e]
    apply f.opNorm_le_bound zero_le_one
    intro y
    change ‖D (S y)‖ ≤ 1 * ‖y.val‖
    exact (hb _).trans_eq (by rw [re,one_mul])
  have matchD (x) : L (A x) = D x := by
    have q : A (S (A.rangeRestrict x) - x) = 0 := by rw [map_sub,re]; exact sub_self _
    have h := hb (S (A.rangeRestrict x) - x)
    rw [q,norm_zero,norm_le_zero_iff,map_sub,sub_eq_zero] at h
    exact (hL (A.rangeRestrict x)).trans h
  obtain ⟨u,rfl⟩ := (InnerProductSpace.toDual ℝ (TraceSpace ρ)).surjective L
  refine ⟨u,by simpa using le,fun t => ?_⟩
  simpa only [A,D,Finsupp.linearCombination_single,one_smul,
    InnerProductSpace.toDual_apply_apply] using matchD (Finsupp.single t 1)

end
end Foundations.Substitutions.WilsonTick.CloverNative
