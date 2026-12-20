import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordField

/-! # Wilson words on the actual common boundary law -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}

abbrev Config (g : GaugeGroup) (slope : ℝ) (N p : ℕ) :=
  Configuration g (ravelLattice g slope N p)

def PlaneLocal (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (F : Config g slope N p → ℝ) :=
  ∀ U V, (∀ e, PZ ((p+1)*(N+2)) e → U e = V e) → F U = F V

def plane (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (F G : Config g slope N p → ℝ) :=
  let W := ravelWilsonFamily g slope
  planeBilinear W.haar ((p+1)*(N+2)) (W.beta N p) F G

variable {F G : Config g slope N p → ℝ}

theorem plane_symm (F G : Config g slope N p → ℝ) :
    plane g slope N p F G = plane g slope N p G F := by
  unfold plane planeBilinear
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm (halfAmplitude _ _ F z)]

theorem plane_eq (cf : Continuous F) (cg : Continuous G)
    (hf : PlaneLocal g slope N p F) (hg : PlaneLocal g slope N p G) :
    plane g slope N p F G = ∫ U, F U * G (reflConf U) ∂law g slope N p := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  have hl := ravel_lattice_even (g := g) slope N p
  apply planeBilinear_eq W.haar hl (ravel_h_ge N p) cf cg
  · intro U
    apply hf
    intro e he
    rcases he with hp | hp
    · rw [reconS_pos hp]; rfl
    · rw [reconS_plane hp]; rfl
  · intro U
    apply hg
    intro e he
    rcases he with hp | hp
    · rw [reconS_pos hp]; rfl
    · rw [reconS_plane hp]
      show U e = orientAxis e.2 (U (reflLinkS e))
      rw [reflLinkS_plane hl hp]
      simp [orientAxis,hp.1]

theorem plane_one (cf : Continuous F) (hf : PlaneLocal g slope N p F) :
    plane g slope N p F (fun _ => 1) = ∫ U, F U ∂law g slope N p := by
  rw [plane_eq cf continuous_const hf (fun _ _ _ => rfl)]
  simp only [mul_one]

theorem field_plane {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hz : 0 < traceNormalization g slope N) (big : 3 ≤ (p+1)*(N+2))
    (hx : Inside g slope N p x) (hy : Fits g slope N p y) :
    moment g slope N p (join x y) = (plane g slope N p (field g slope N p x)
      (field g slope N p (advance y 1)) : ℂ) := by
  rw [field_integral hz,plane_eq (field_cont _ _ _ _ _) (field_cont _ _ _ _ _)
    (field_local big hx) (field_local big hy.next_inside)]
  exact congrArg Complex.ofReal (integral_congr_ae (Eventually.of_forall (field_join big x hy)))

theorem plane_nonneg (F : Config g slope N p → ℝ) :
    0 ≤ plane g slope N p F F := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  apply integral_nonneg
  intro z
  exact mul_nonneg (div_nonneg (Real.exp_pos _).le
    (wilsonPartition_pos _ _ W.haar).le) (mul_self_nonneg _)

end
end Foundations.Substitutions.WilsonTick.CloverNative
