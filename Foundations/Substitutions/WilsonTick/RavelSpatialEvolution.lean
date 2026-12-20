import Foundations.Substitutions.WilsonTick.RavelSpatialShift

/-! # A common positive contraction semigroup on all spatial probes -/
namespace Foundations.Substitutions.WilsonTick.TraceGram
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace NNReal
noncomputable section
variable {α : Type*} (K : TraceGram α)

def inject : K.Pre →L[ℂ] K.Space :=
  (UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (SeparationQuotient.mkCLM ℂ K.Pre)

theorem inject_inner (x y : K.Pre) :
    ⟪K.inject x,K.inject y⟫_ℂ = ⟪x,y⟫_ℂ := by
  change ⟪((SeparationQuotient.mk x : SeparationQuotient K.Pre) : K.Space),((SeparationQuotient.mk y : SeparationQuotient K.Pre) : K.Space)⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe,SeparationQuotient.inner_mk_mk]

theorem inject_norm (x : K.Pre) : ‖K.inject x‖ = ‖x‖ := by
  change ‖((SeparationQuotient.mk x : SeparationQuotient K.Pre) : K.Space)‖ = _
  rw [UniformSpace.Completion.norm_coe,SeparationQuotient.norm_mk]

theorem dense_inject : DenseRange K.inject :=
  UniformSpace.Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem shift_add (s t : ℝ≥0) (x : K.Pre) : K.shift (s+t) x = K.shift s (K.shift t x) := by
  induction x using K.pre_induction with
  | zero => simp
  | add x y a b => simp only [map_add,a,b]
  | atom i z =>
    have e : later (s+t) i = later s (later t i) := by
      simp [later,add_comm s t,add_assoc]
    rw [map_smul,map_smul,map_smul,shift_atom,shift_atom,shift_atom,e]

namespace TimeLaw
variable {K} (L : K.TimeLaw)

def preOp (t : ℝ≥0) : K.Pre →L[ℂ] K.Pre :=
  (K.shift t).mkContinuous 1 fun x => by rw [one_mul]; exact L.contraction t x

def quotientOp (t : ℝ≥0) : SeparationQuotient K.Pre →L[ℂ] K.Space :=
  SeparationQuotient.liftCLM (K.inject.comp (L.preOp t)) fun x y hxy => by
    change K.inject (L.preOp t x) = K.inject (L.preOp t y)
    rw [← sub_eq_zero,← map_sub,← map_sub,← norm_eq_zero,K.inject_norm]
    rw [Metric.inseparable_iff,dist_eq_norm] at hxy
    exact le_antisymm ((L.contraction t _).trans_eq hxy) (norm_nonneg _)

def op (t : ℝ≥0) : K.Space →L[ℂ] K.Space :=
  (L.quotientOp t).extend (UniformSpace.Completion.toComplL (𝕜 := ℂ))

theorem op_inject (t : ℝ≥0) (x : K.Pre) :
    L.op t (K.inject x) = K.inject (K.shift t x) := by
  have a : L.op t ((SeparationQuotient.mk x : SeparationQuotient K.Pre) : K.Space) =
      L.quotientOp t (SeparationQuotient.mk x) :=
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe _) _
  exact a

theorem op_state (t : ℝ≥0) (i : SpaceTimeIndex α) : L.op t (K.state i) = K.state (later t i) := by
  change L.op t (K.inject (K.atom i)) = K.inject (K.atom _)
  rw [op_inject,shift_atom]

theorem op_bound (t : ℝ≥0) (x : K.Space) : ‖L.op t x‖ ≤ ‖x‖ := by
  refine K.dense_inject.induction_on x (isClosed_le (L.op t).continuous.norm continuous_norm) ?_
  intro y
  rw [op_inject,inject_norm,inject_norm]
  exact L.contraction t y

theorem op_symm (t : ℝ≥0) (x y : K.Space) :
    ⟪L.op t x,y⟫_ℂ = ⟪x,L.op t y⟫_ℂ := by
  induction x, y using K.dense_inject.induction_on₂ with
  | hp =>
    exact isClosed_eq ((L.op t).continuous.fst'.inner (𝕜 := ℂ) continuous_snd)
      (continuous_fst.inner (𝕜 := ℂ) ((L.op t).continuous.snd'))
  | h a b =>
    rw [op_inject,op_inject,inject_inner,inject_inner]
    exact L.symm t a b

theorem op_add (s t : ℝ≥0) (x : K.Space) : L.op (s+t) x = L.op s (L.op t x) := by
  refine K.dense_inject.induction_on x (isClosed_eq (L.op _).continuous
    ((L.op s).continuous.comp (L.op t).continuous)) ?_
  intro y
  rw [op_inject,op_inject,op_inject,shift_add]

theorem op_zero (x : K.Space) : L.op 0 x = x := by
  refine K.dense_inject.induction_on x (isClosed_eq (L.op 0).continuous continuous_id) ?_
  intro y
  rw [op_inject]
  congr 1
  induction y using K.pre_induction with
  | zero => simp
  | add a b ha hb => rw [map_add,ha,hb]
  | atom i z => rw [map_smul,shift_atom,show later 0 i = i by simp [later]]

theorem op_positive (t : ℝ≥0) (x : K.Space) : 0 ≤ (⟪x,L.op t x⟫_ℂ).re := by
  have e := L.op_add (t/2) (t/2) x
  rw [add_halves] at e
  rw [e,← L.op_symm]
  have p : ‖L.op (t/2) x‖^2 = (⟪L.op (t/2) x,L.op (t/2) x⟫_ℂ).re :=
    @norm_sq_eq_re_inner ℂ _ _ _ _ _
  exact p ▸ sq_nonneg _

end TimeLaw
end
end Foundations.Substitutions.WilsonTick.TraceGram
#print axioms Foundations.Substitutions.WilsonTick.TraceGram.TimeLaw.op_add
#print axioms Foundations.Substitutions.WilsonTick.TraceGram.TimeLaw.op_positive
