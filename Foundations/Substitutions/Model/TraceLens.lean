import Foundations.Substitutions.Model.MassGeometryResponse

/-! The source amplitude changes route costs affinely. A flat-clock tie
is broken by the field profile and not by the size of a positive drive. -/
namespace Foundations.Substitutions.Model
noncomputable section
variable {V E : Type*}
    (s t : E → V) (w : E → ℝ)

theorem scale_screened [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (μ : ℝ) (φ ρ : V → ℝ)
    (h : (geometryOperator s t w μ).mulVec φ = ρ) (m : ℝ) :
    (geometryOperator s t w μ).mulVec (m • φ) = m • ρ := by
  rw [Matrix.mulVec_smul,h]

def traceCost (φ : V → ℝ) (l : List E) := (l.map (edgeMetricLength s t w φ)).sum

theorem trace_affine (φ : V → ℝ) (l : List E) (m : ℝ) :
    traceCost s t w (m • φ) l =
      traceCost s t w 0 l + m * (traceCost s t w φ l - traceCost s t w 0 l) := by
  induction l with
  | nil => simp [traceCost]
  | cons e l ih =>
    change edgeMetricLength s t w (m • φ) e + traceCost s t w (m • φ) l = _
    rw [ih]
    simp only [traceCost,List.map_cons,List.sum_cons,edgeMetricLength,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    ring

theorem positive_drive_order (φ : V → ℝ) (p q : List E)
    (tie : traceCost s t w 0 p = traceCost s t w 0 q)
    {m : ℝ} (hm : 0 < m) :
    traceCost s t w (m • φ) p < traceCost s t w (m • φ) q ↔
    traceCost s t w φ p < traceCost s t w φ q := by
  rw [trace_affine,trace_affine,tie,add_lt_add_iff_left,mul_lt_mul_iff_right₀ hm,
      sub_lt_sub_iff_right]

theorem bypass (φ : V → ℝ) (straight detour : List E)
    (saving : traceCost s t w φ detour - traceCost s t w 0 detour <
      traceCost s t w φ straight - traceCost s t w 0 straight) (m : ℝ) :
    traceCost s t w (m • φ) detour < traceCost s t w (m • φ) straight ↔
      (traceCost s t w 0 detour - traceCost s t w 0 straight) /
        ((traceCost s t w φ straight - traceCost s t w 0 straight) -
        (traceCost s t w φ detour - traceCost s t w 0 detour)) < m := by
  rw [trace_affine,trace_affine,div_lt_iff₀ (sub_pos.mpr saving)]
  constructor <;> intro h <;> linarith

end
end Foundations.Substitutions.Model
