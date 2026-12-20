import Foundations.Substitutions.WilsonTick.PhaseDifferenceStep
import Foundations.Substitutions.WilsonTick.RavelNestedBand

/-! # From Wilson time differences to the selected Wightman spectrum

All finite tests can depend on the word and time. Each test uses the
same Wilson family and prescribed order. Only a one-sided real estimate
is required, with no atom, product of phase means, or counting limit.
-/
namespace Foundations.Substitutions.WilsonTick.PhaseDifference
open MeasureTheory Filter Topology Set _root_.YangMills
open CloverSplit (nested nested_limit)
noncomputable section
variable {g : GaugeGroup} {C : WilsonFamily g} {o : ℕ → ℕ}

structure Read (C : WilsonFamily g) where
  arity : ℕ
  labels : Fin arity → C.Token
  test : WilsonFamily.SeparatedTest arity

variable (T : Hierarchy C)

def Read.phase (r : Read C) (i : T.Character) : ℝ :=
  (∫ x, r.test x * T.correlation (some i) (T.project ∘ r.labels) x).re

def Read.finite (r : Read C) (o : ℕ → ℕ) (a : ℕ × ℕ) :=
  (C.smear a.2 (o a.1) r.labels r.test).re

def Read.summable (r : Read C) : Prop :=
  Integrable (Function.uncurry fun (i : T.Character) (x : Points r.arity) =>
    r.test x * T.correlation (some i) (T.project ∘ r.labels) x)
    (T.phaseMeasure.prod volume)

theorem read_limit (h : T.Properties o) (r : Read C) (hi : r.summable T) :
    Tendsto (r.finite o) nested (𝓝 (∫ i, r.phase T i ∂T.phaseMeasure)) := by
  obtain ⟨ok,row,mesh,vol⟩ := h.wilson _ r.labels r.test
  have a := oai_smeared_mixture_eq T h.reconstruction (T.project ∘ r.labels) r.test hi
  have i : Integrable (fun i => ∫ x, r.test x * T.correlation (some i)
      (T.project ∘ r.labels) x) T.phaseMeasure := hi.integral_prod_left
  have e : (∫ i, r.phase T i ∂T.phaseMeasure) =
      (∫ x, r.test x * T.correlation none (T.project ∘ r.labels) x).re :=
    (integral_re i).trans (congrArg Complex.re a)
  rw [e]
  exact nested_limit (X := fun j N => (C.smear N (o j) r.labels r.test).re)
    (Y := fun j => (row (o j)).re)
    (ok.mono fun j hj => (Complex.continuous_re.tendsto _).comp (mesh _ hj))
    ((Complex.continuous_re.tendsto _).comp vol)

theorem finite_sum_limit (h : T.Properties o) (r : List (Read C))
    (hi : ∀ x ∈ r, x.summable T) :
    Tendsto (fun a => (r.map fun x => x.finite o a).sum) nested
      (𝓝 (∫ i, (r.map fun x => x.phase T i).sum ∂T.phaseMeasure)) ∧
    Integrable (fun i => (r.map fun x => x.phase T i).sum) T.phaseMeasure := by
  induction r with
  | nil => simp
  | cons x r ih =>
    obtain ⟨t,i⟩ := ih (fun y hy => hi y (List.mem_cons_of_mem _ hy))
    have hx := hi x (by simp)
    have a : Integrable (x.phase T) T.phaseMeasure :=
      (show Integrable (fun i => ∫ z, x.test z * T.correlation (some i)
        (T.project ∘ x.labels) z) T.phaseMeasure from hx.integral_prod_left).re
    simp only [List.map_cons,List.sum_cons]
    rw [integral_add a i]
    exact ⟨(read_limit T h x hx).add t,a.add i⟩

/-- Admissible representation of a reflected difference by actual separated
tests. Negative coefficients may be included in the test functions. -/
def Paid (o : ℕ → ℕ) (m : ℝ) (v : T.H.carrier) : Prop :=
  ∃ B : T.Character → ℝ → ℝ, (∀ i, Reflected (B i)) ∧
    (∀ t, Continuous fun i => B i t) ∧
    (∃ c : ℝ, ∀ t, 0 < t → B T.selected t = connected T.theory v t + c) ∧
    ∃ K t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∃ r : List (Read C),
      (∀ x ∈ r, x.summable T) ∧
      (∀ i, (r.map fun x => x.phase T i).sum = second (B i) 1 t) ∧
      ∀ᶠ j in atTop, ∀ᶠ N in atTop,
        (r.map fun x => x.finite o (j,N)).sum ≤ K * Real.exp (-m*t)

theorem paid_decay (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    {v : T.H.carrier} (w : Paid T o m v) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → connected T.theory v t ≤ K * Real.exp (-m*t) := by
  have : IsProbabilityMeasure T.phaseMeasure := h.reconstruction.normalized
  have : T.phaseMeasure.IsOpenPosMeasure := h.reconstruction.fullSupport
  obtain ⟨B,gram,cont,id,K,t₀,tests⟩ := w
  apply selected_decay (P := T.phaseMeasure) T.theory h.reconstruction.axioms v
    T.selected hm gram cont _ id
  apply increment_bound cont hm (C := K) (T := t₀)
  intro t ht
  obtain ⟨r,hi,eq,b⟩ := tests t ht
  have lim := (finite_sum_limit T h r hi).1
  simp_rw [eq] at lim
  exact le_of_tendsto lim b

theorem gap_of_dense_reads (h : T.Properties o) {m : ℝ} (hm : 0 < m)
    (dense : ∀ x : T.H.carrier, inner ℂ T.theory.fields.vacuum.1 x = 0 →
      x ∈ closure (Submodule.span ℂ
        (centered T.theory '' {v | Paid T o m v}) : Set T.H.carrier)) :
    OAIWightmanMassGapPos T.theory := by
  have a := h.reconstruction.axioms
  refine oai_wightman_mass_gap_pos_of_span_matrix_element_decay T.theory a.w0 a.w2
    hm _ dense ?_
  rintro _ ⟨v,paid,rfl⟩
  obtain ⟨K,b⟩ := paid_decay T h hm paid
  refine ⟨K,fun t ht => ?_⟩
  have e := b t ht
  unfold connected vacuumPart at e
  rw [Complex.ofReal_pow,oaiSpectralLaplace_imag T.theory a.w0 v ht,
    ← oai_euclideanSemigroup_connected_inner T.theory a.w0 a.w1 a.w2 v ht] at e
  exact e

end
end Foundations.Substitutions.WilsonTick.PhaseDifference
#print axioms Foundations.Substitutions.WilsonTick.PhaseDifference.gap_of_dense_reads
