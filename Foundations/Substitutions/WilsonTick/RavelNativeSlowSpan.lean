import Foundations.Substitutions.WilsonTick.RavelSlowPlacements

/-! # Passing from slow signed edits to the trace direction -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Topology
open scoped Matrix.Norms.Frobenius
noncomputable section
attribute [local instance] YM.Gauge.frobInner
variable {g : GaugeGroup} {L : ℕ+} {m : ℕ} {s : ℝ}
  {haar : Measure g.image} [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

def linkProbe (g : GaugeGroup) (l : ℕ+) (A : (gaugeCore g).Mat) (V : Configuration g l) :=
  inner ℝ A ((gaugeCore g).mat (plaquette V 0 0 1))

theorem linkProbe_cont (A : (gaugeCore g).Mat) :
    Continuous (linkProbe g (dyadicLen L m) A) :=
  continuous_const.inner ((gaugeCore g).continuous_mat.comp (plaquette_continuous _ _ _))

theorem probe_difference (len : 1 < (dyadicLen L m).val) (v : g.image)
    (A : (gaugeCore g).Mat) (k : ℕ) :
    linkDifference v (linkProbe g (dyadicLen L m) A) k =
      linkProbe g (dyadicLen L m) ((ContactSplit.jump (gaugeCore g) v⁻¹ ^ k) A) := by
  let G := gaugeCore g
  have shift (u P : G.El) (B : G.Mat) :
      inner ℝ B (G.mat (u*P)) - inner ℝ B (G.mat P) =
      inner ℝ (ContactSplit.jump G u⁻¹ B) (G.mat P) := by
    rw [ContactSplit.jump_pair,inv_inv,G.mat_mul,← inner_sub_right]
    rfl
  induction k with
  | zero => simp [linkDifference]
  | succ k ih =>
    rw [linkDifference,ih,pow_succ' (ContactSplit.jump (gaugeCore g) v⁻¹),Module.End.mul_apply]
    funext U
    have eq : plaquette (editLink (0,0) v U) 0 0 1 = v * plaquette U 0 0 1 :=
      first_edit len 0 baseFace v U
    unfold linkDiff linkProbe
    rw [eq]
    exact shift v (plaquette U 0 0 1) _

def probePair (F : FineRead haar L s) (m M : ℕ) :
    (gaugeCore g).Mat →ₗ[ℝ] ℝ where
  toFun A := finePair F (linkProbe g (dyadicLen L m) A) M
  map_add' A B := by
    let D := dyadicDown (g := g) L m M
    have hi (X : (gaugeCore g).Mat) : Integrable
        (fun U => F.value M U * linkProbe g (dyadicLen L m) X (D U)) (fineLaw haar L s M) :=
      wilsonRealInt ((F.cont M).mul ((linkProbe_cont X).comp (dyadicDown_continuous _ _ _)))
    rw [finePair,finePair,finePair,← integral_add (hi A) (hi B)]
    apply integral_congr_ae
    filter_upwards with U
    simp only [linkProbe,inner_add_left,mul_add,D]
  map_smul' c A := by
    change finePair F _ M = c * finePair F (linkProbe g (dyadicLen L m) A) M
    rw [finePair,finePair,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    simp only [linkProbe,real_inner_smul_left,mul_left_comm]

set_option maxRecDepth 5000 in
theorem span_slow (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (F : FineRead haar L s) (m : ℕ) (A : (gaugeCore g).Mat)
    (mem : A ∈ ContactSplit.slowDirections (gaugeCore g) s 48) :
    Tendsto (fun M => probePair F m M A) atTop (𝓝 0) := by
  induction mem using Submodule.span_induction with
  | mem A h =>
    obtain ⟨v,small,B,rfl⟩ := h
    let u : g.image := v
    have a := difference_slow hs len F u small (linkProbe_cont (L := L) (m := m) B)
    rw [probe_difference (len m) u B 48] at a
    exact a
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simpa only [map_add,add_zero] using h₁.add h₂
  | smul c _ _ h => simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul c

theorem moving_trace_slow (hs : 0 < s) (len : ∀ j, 1 < (dyadicLen L j).val)
    (F : FineRead haar L s) (m : ℕ) (S : ContactSplit (gaugeCore g)) :
    Tendsto (finePair F (linkProbe g (dyadicLen L m) (1-S.Q))) atTop (𝓝 0) :=
  span_slow hs len F m _ (ContactSplit.trace_in_slow_span _ S s 48)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.moving_trace_slow
