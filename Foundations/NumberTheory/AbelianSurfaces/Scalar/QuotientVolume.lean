/- Ravel Project, various models
Bound quotient masses by averaging over a moving open set. No choice
of fundamental domain or Haar disintegration is needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PeriodWindow
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
variable {G X : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [MeasurableSpace X] [MulAction G X] [MeasurableSMul₂ G X]
    (dg : Measure G) [SFinite dg] [dg.IsMulRightInvariant]
    (m : Measure X) [SFinite m] [SMulInvariantMeasure G X m]

theorem patch_fubini (x : X) (K H L : Set G) (Ω E : Set X)
    (me : MeasurableSet E) (mo : MeasurableSet Ω) (ml : MeasurableSet L)
    (orbit : ∀ y ∈ Ω, ∃ h ∈ H, h • y = x)
    (enlarge : ∀ k ∈ K, ∀ h ∈ H, k*h ∈ L) :
    dg ((fun k : G => k • x) ⁻¹' E ∩ K) * m Ω ≤ m E * dg L := by
  let S : Set (G × X) := {z | z.1 ∈ L ∧ z.1 • z.2 ∈ E}
  have ms : MeasurableSet S :=
    (ml.preimage measurable_fst).inter (me.preimage (measurable_fst.smul measurable_snd))
  let T := (fun k : G => k • x) ⁻¹' E ∩ K
  have lower : dg T * m Ω ≤ (dg.prod m) S := by
    rw [Measure.prod_apply_symm ms,← setLIntegral_const]
    apply le_trans _ (setLIntegral_le_lintegral Ω _)
    apply setLIntegral_mono' mo
    intro y hy
    obtain ⟨h,hh,e⟩ := orbit y hy
    rw [← measure_preimage_mul_right dg h ((fun k => (k,y)) ⁻¹' S)]
    apply measure_mono
    intro k hk
    exact ⟨enlarge k hk.2 h hh,show (k*h) • y ∈ E by rw [mul_smul,e]; exact hk.1⟩
  apply lower.trans
  rw [Measure.prod_apply ms,← setLIntegral_const,← lintegral_indicator ml]
  apply lintegral_mono
  intro k
  by_cases hk : k ∈ L
  · rw [Set.indicator_of_mem hk,← measure_preimage_smul m k E]
    exact measure_mono fun _ h => h.2
  · rw [Set.indicator_of_notMem hk]
    exact le_trans (measure_mono (show (fun x => (k,x)) ⁻¹' S ⊆ ∅ from
      fun _ h => hk h.1)) (by simp)

theorem compact_push (x : X) (K H L : Set G) (Ω : Set X)
    (mo : MeasurableSet Ω) (ml : MeasurableSet L) (pos : 0 < m Ω) (fin : m Ω ≠ ⊤)
    (orbit : ∀ y ∈ Ω, ∃ h ∈ H, h • y = x)
    (enlarge : ∀ k ∈ K, ∀ h ∈ H, k*h ∈ L) :
    (dg.restrict K).map (fun k => k • x) ≤ (dg L / m Ω) • m := by
  refine Measure.le_iff.mpr fun E me => ?_
  have c : Measurable (fun k : G => k • x) := measurable_id.smul measurable_const
  rw [Measure.map_apply c me,Measure.restrict_apply (me.preimage c),
    Measure.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_right_comm (dg L),← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl pos.ne') (Or.inl fin),mul_comm (dg L)]
  exact patch_fubini dg m x K H L Ω E me mo ml orbit enlarge

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
