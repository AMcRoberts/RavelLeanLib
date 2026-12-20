/- Ravel Project, various models
A compact patch in a homogeneous space under a right translation.
Only the number of left translates covering the conjugated patch enters. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.UniformVolume
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Set MeasureTheory Topology Betti
open scoped Pointwise ENNReal
noncomputable section
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (dg : Measure G) [dg.IsMulRightInvariant]
    (m : Measure X) [SMulInvariantMeasure G X m]

theorem translated_patch {I : Type} (s : Finset I) (δ : I → G)
    (B K : Set G) (a : G) (x : X) (C : ℝ≥0∞)
    (pres : ∀ i : I, ∀ E : Set G, dg ((fun b => (a⁻¹ * δ i)⁻¹ * b) ⁻¹' E) = dg E)
    (small : (dg.restrict K).map (fun k : G => k • x) ≤ C • m)
    (cover : ∀ b ∈ B, ∃ i ∈ s, ∃ k ∈ K, a*b*a⁻¹ = δ i*k) :
    (dg.restrict B).map (fun b : G => (b*a⁻¹) • x) ≤ (s.card * C) • m := by
  refine Measure.le_iff.mpr fun E me => ?_
  have mj : Measurable (fun b : G => (b*a⁻¹) • x) :=
    (measurable_id.mul measurable_const).smul measurable_const
  have mk : Measurable (fun k : G => k • x) := measurable_id.smul measurable_const
  rw [Measure.map_apply mj me,Measure.restrict_apply (me.preimage mj),
    Measure.smul_apply,smul_eq_mul,mul_assoc]
  let A (i : I) := a⁻¹ * δ i
  let S (i : I) := ((fun k : G => k • x) ⁻¹' ((fun y => A i • y) ⁻¹' E)) ∩ K
  let T (i : I) := (fun z : G => (A i)⁻¹*z) ⁻¹' S i
  have cost (i : I) : dg (T i) ≤ C * m E := by
    unfold T S
    rw [show dg ((fun z => (A i)⁻¹ * z) ⁻¹' _) = _ from pres i _]
    have h := small ((fun y => A i • y) ⁻¹' E)
    have mo : MeasurableSet ((fun y => A i • y) ⁻¹' E) := me.preimage (measurable_const.smul measurable_id)
    rw [Measure.map_apply mk mo,Measure.restrict_apply (mo.preimage mk),
      Measure.smul_apply,smul_eq_mul,measure_preimage_smul] at h
    exact h
  rw [← measure_preimage_mul_right dg a]
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le s T).trans ?_)
  · intro z hz
    obtain ⟨i,hi,k,hk,e⟩ := cover (z*a) hz.2
    rw [← mul_assoc a z a,mul_inv_cancel_right] at e
    have eq : z = A i * k := by
      change z = a⁻¹ * δ i * k
      rw [mul_assoc,← e,inv_mul_cancel_left]
    have he : z • x ∈ E := by
      have h : (z*a*a⁻¹) • x ∈ E := hz.1
      rwa [mul_inv_cancel_right] at h
    refine mem_iUnion₂.mpr ⟨i,hi,?_⟩
    change (A i)⁻¹ * z ∈ S i
    rw [eq,inv_mul_cancel_left]
    exact ⟨show A i • k • x ∈ E by rw [← mul_smul,← eq]; exact he,hk⟩
  · exact (Finset.sum_le_sum (fun i _ => cost i)).trans (by simp)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
