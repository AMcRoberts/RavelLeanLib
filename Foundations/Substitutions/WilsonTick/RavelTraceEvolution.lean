import Foundations.Substitutions.WilsonTick.RavelTraceVector

/-! # Positive-time propagation and dyadic consistency in the trace sector -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
open scoped InnerProductSpace
noncomputable section
variable {ρ : Measure ℝ} (hn : ρ (Iio 0) = 0) {s t : ℝ}

include hn in
theorem evolve_mem (ht : 0 ≤ t) (x : TraceSpace ρ) :
    MemLp (fun E => timeFactor t E * x E) 2 ρ := by
  have a : Continuous (timeFactor t) := by unfold timeFactor; fun_prop
  apply (Lp.memLp x).of_le (a.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
  filter_upwards [timeFactor_bound hn ht] with E he
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) he

def evolveRaw (ht : 0 ≤ t) (x : TraceSpace ρ) : TraceSpace ρ :=
  (evolve_mem hn ht x).toLp _

theorem evolveRaw_ae (ht : 0 ≤ t) (x : TraceSpace ρ) :
    ⇑(evolveRaw hn ht x) =ᵐ[ρ] fun E => timeFactor t E * x E :=
  (evolve_mem hn ht x).coeFn_toLp

def evolveLinear (ht : 0 ≤ t) : TraceSpace ρ →ₗ[ℂ] TraceSpace ρ where
  toFun := evolveRaw hn ht
  map_add' x y := by
    apply Lp.ext
    filter_upwards [evolveRaw_ae hn ht (x+y),Lp.coeFn_add x y,
      Lp.coeFn_add (evolveRaw hn ht x) (evolveRaw hn ht y),evolveRaw_ae hn ht x,
      evolveRaw_ae hn ht y] with E a b c d e
    rw [a,b,c,Pi.add_apply,Pi.add_apply,d,e,mul_add]
  map_smul' z x := by
    change evolveRaw hn ht (z • x) = z • evolveRaw hn ht x
    apply Lp.ext
    filter_upwards [evolveRaw_ae hn ht (z • x),Lp.coeFn_smul z x,
      Lp.coeFn_smul z (evolveRaw hn ht x),evolveRaw_ae hn ht x] with E a b c d
    rw [a,b,c,Pi.smul_apply,Pi.smul_apply,d]
    simp only [smul_eq_mul]
    ring

theorem evolve_bound (ht : 0 ≤ t) (x : TraceSpace ρ) :
    ‖evolveLinear hn ht x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [evolveRaw_ae hn ht x,timeFactor_bound hn ht] with E a b
  change ‖evolveRaw hn ht x E‖ ≤ _
  rw [a,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) b

def evolve (ht : 0 ≤ t) : TraceSpace ρ →L[ℂ] TraceSpace ρ :=
  (evolveLinear hn ht).mkContinuous 1 (evolve_bound hn ht)

theorem evolve_ae (ht : 0 ≤ t) (x : TraceSpace ρ) :
    ⇑(evolve hn ht x) =ᵐ[ρ] fun E => timeFactor t E * x E := evolveRaw_ae hn ht x

theorem evolve_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : TraceSpace ρ) :
    evolve hn (add_nonneg hs ht) x = evolve hn hs (evolve hn ht x) := by
  apply Lp.ext
  filter_upwards [evolve_ae hn (add_nonneg hs ht) x,evolve_ae hn hs (evolve hn ht x),
    evolve_ae hn ht x] with E a b c
  rw [a,b,c,timeFactor_add,mul_assoc]

theorem evolve_half (ht : 0 ≤ t) (x : TraceSpace ρ) :
    evolve hn ht x = evolve hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) (evolve hn (div_nonneg ht (by norm_num : (0:ℝ) ≤ 2)) x) := by
  rw [← evolve_add]
  simp only [add_halves]

theorem evolve_trace (cut : HasEnergyCutoffs ρ) (hs : 0 < s) (ht : 0 ≤ t) :
    evolve hn ht (traceState cut hs) = traceState cut (add_pos_of_nonneg_of_pos ht hs) := by
  apply Lp.ext
  filter_upwards [evolve_ae hn ht (traceState cut hs),traceState_ae cut hs,
    traceState_ae cut (add_pos_of_nonneg_of_pos ht hs)] with E a b c
  rw [a,b,c,timeFactor_add]

theorem evolve_cut (cut : HasEnergyCutoffs ρ) (ht : 0 < t) :
    let x := traceState cut (half_pos ht)
    spectralSquare ρ t = zoomWeight t * ‖x - evolve hn ht.le x‖^2 := by
  intro x
  unfold x
  rw [evolve_trace,spectralSquare_eq cut ht,← traceState_crossing cut ht]
  simp only [add_comm t (t/2)]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.evolve_half
#print axioms Foundations.Substitutions.WilsonTick.evolve_cut
