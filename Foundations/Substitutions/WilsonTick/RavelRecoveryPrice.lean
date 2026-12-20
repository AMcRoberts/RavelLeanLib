import Foundations.Substitutions.WilsonTick.RavelRecoveryMean

/-! # Recovering the Wilson cell with its exact normal component -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section
variable {g : GaugeGroup} {l : ℕ+}

section Normal
open scoped Matrix.Norms.Frobenius
attribute [local instance] YM.Gauge.frobInner

def normalPrice (u : g.image) :=
  let G := gaugeCore g
  let A := G.mat u - 1
  ‖A - G.lie.starProjection A‖^2 / ((g.n+1 : ℕ) : ℝ)

theorem normalPrice_split (u : g.image) :
    normalPrice u = 2 * holonomyEnergy u - ‖(gaugeCore g).curvature u‖^2 := by
  let G := gaugeCore g
  let A := G.mat u - 1
  let m : ℝ := (g.n+1 : ℕ)
  have hm : 0 < m := by unfold m; positivity
  have sq := G.lie.norm_sq_eq_add_norm_sq_starProjection A
  rw [Submodule.starProjection_orthogonal_val, ← skew_projection G u,G.colorMat_norm,mul_pow,
    G.colorScale_sq] at sq
  have energy : ‖A‖^2 = m * (2*holonomyEnergy u) := by
    have ch := G.chord_price u
    change (‖A‖ / Real.sqrt m)^2 = 2 * holonomyEnergy u at ch
    rw [div_pow,Real.sq_sqrt hm.le] at ch
    exact (div_eq_iff hm.ne').mp ch |>.trans (mul_comm _ _)
  have e : m * (2 * holonomyEnergy u - ‖G.curvature u‖^2) = ‖A - G.lie.starProjection A‖^2 := by
    rw [mul_sub,← energy,sq]
    rw [skew_projection G u]
    change m * _ + _ - m * _ = _
    ring
  exact (div_eq_iff hm.ne').mpr (e.symm.trans (mul_comm _ _))
end Normal

def recoveredPrice (n : ℕ) (x : Site l) (d : Directions) (U : Configuration g l) :=
  (normalPrice (plaquette U x d.val.1 d.val.2) +
    (min ‖recoverFace U d.val.1 d.val.2 n x‖ 2)^2) / 2

private theorem price_split (n : ℕ) (x : Site l) (d : Directions) (U : Configuration g l) :
    recoveredPrice n x d U =
      (2 * plaqEnergy x d U - ‖actualFace U d.val.1 d.val.2 x‖^2 +
        (min ‖recoverFace U d.val.1 d.val.2 n x‖ 2)^2) / 2 := by
  rw [recoveredPrice,normalPrice_split]
  rfl

theorem recoveredPrice_continuous (n : ℕ) (x : Site l) (d : Directions) :
    Continuous (recoveredPrice (g := g) n x d) := by
  have cf : Continuous (fun U : Configuration g l => actualFace U d.val.1 d.val.2 x) :=
    (gaugeCore g).continuous_curvature.comp (plaquette_continuous x d.val.1 d.val.2)
  have cr : Continuous (fun U : Configuration g l => recoverFace U d.val.1 d.val.2 n x) := by
    have h := cf.sub (sweep_residual_continuous d.val.1 d.val.2 n x)
    change Continuous (fun U : Configuration g l => actualFace U d.val.1 d.val.2 x -
      (actualFace U d.val.1 d.val.2 x - recoverFace U d.val.1 d.val.2 n x)) at h
    simpa only [sub_sub_cancel] using h
  unfold recoveredPrice
  simp_rw [normalPrice_split]
  exact (((plaqEnergy_continuous x d).const_mul 2 |>.sub (cf.norm.pow 2)).add
    ((cr.norm.min continuous_const).pow 2)).div_const _

theorem price_bounds (n : ℕ) (x : Site l) (d : Directions) (U : Configuration g l) :
    |plaqEnergy x d U| ≤ 2 ∧ |recoveredPrice n x d U| ≤ 4 := by
  let u := plaquette U x d.val.1 d.val.2
  let G := gaugeCore g
  have a : G.chord u ^ 2 = 2 * plaqEnergy x d U := G.chord_price u
  have b := pow_le_pow_left₀ (G.chord_nonneg u) (G.chord_le_two u) 2
  have h : 0 ≤ 2 * plaqEnergy x d U - ‖actualFace U d.val.1 d.val.2 x‖^2 := (curvature_loss u).1
  rw [price_split,abs_le,abs_le]
  have c := pow_le_pow_left₀ (le_min (norm_nonneg (recoverFace U d.val.1 d.val.2 n x))
    (by norm_num : (0:ℝ) ≤ 2)) (min_le_right _ _) 2
  constructor <;> constructor <;> nlinarith [sq_nonneg (G.chord u),
    sq_nonneg ‖actualFace U d.val.1 d.val.2 x‖,
    sq_nonneg (min ‖recoverFace U d.val.1 d.val.2 n x‖ 2)]

private theorem diff_sq {V : Type} [NormedAddCommGroup V] (a b : V) (ha : ‖a‖ ≤ 2) :
    |‖a‖^2 - (min ‖b‖ 2)^2| ≤ 4 * ‖a-b‖ := by
  have h : |‖a‖ - min ‖b‖ 2| ≤ ‖a-b‖ := by
    have r := abs_le.mp (abs_norm_sub_norm_le a b)
    rw [abs_le]
    rcases le_total ‖b‖ 2 with hb|hb
    · rwa [min_eq_left hb]
    · rw [min_eq_right hb]
      constructor <;> linarith [norm_nonneg (a-b)]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (le_min (norm_nonneg _) (by norm_num)))]
  exact mul_le_mul (by linarith [min_le_right ‖b‖ (2:ℝ)]) h (abs_nonneg _) (by norm_num)

theorem price_error (n : ℕ) (x : Site l) (d : Directions) (U : Configuration g l) :
    |plaqEnergy x d U - recoveredPrice n x d U|^2 ≤ 4 * recoveryLoss d.val.1 d.val.2 n U := by
  let a := actualFace U d.val.1 d.val.2
  let b := recoverFace U d.val.1 d.val.2 n
  let u := plaquette U x d.val.1 d.val.2
  let G := gaugeCore g
  have h := diff_sq (a x) (b x) ((G.curvature_norm u).trans (G.chord_le_two u))
  have e : plaqEnergy x d U - recoveredPrice n x d U =
      (‖a x‖^2 - (min ‖b x‖ 2)^2)/2 := by rw [price_split]; unfold a b; ring
  have q : ‖a x - b x‖ ≤ ‖a-b‖ := PiLp.norm_apply_le (a-b) x
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ 4 * ‖a-b‖^2
  apply (pow_le_pow_left₀ (by positivity) (div_le_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
    (show _ ≤ 2 * ‖a-b‖ * 2 by linarith [h])) 2).trans_eq
  ring

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.price_error
