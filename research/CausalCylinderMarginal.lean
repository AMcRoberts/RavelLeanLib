import research.CausalCylinderEnergyLaw

namespace NativePisotInterface.Singular.Past.Wilson.Energy
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open scoped Classical InnerProductSpace NNReal ENNReal
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ}
  {K : Record (allWords D A) W S row base rows} (B : Action D A K)
  (hs : 0 < slope) {s : Set ℝ}
local notation "E" => CrossTime.sectorSpace B

def axisTime (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

theorem time_measurable : Measurable YangMills.time := by unfold YangMills.time; fun_prop

theorem axis_char (μ : Measure Spacetime) (t : ℝ) :
    charFun (μ.map YangMills.time) t = charFun μ (axisTime t) := by
  rw [charFun_apply_real,charFun_apply,integral_map time_measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with p
  simp [axisTime,EuclideanSpace.inner_single_right,YangMills.time]

variable {H : YangMills.HilbertSpace} {Labels : YangMills.FieldLabels}
    (T : WightmanTheory H Labels) (Q : Translation B) (J : CrossTime.sectorSpace B →ₗᵢ[ℂ] H.carrier)


def SpectralIdentity : Prop :=
  ∀ x : H.carrier, ∀ p : Spacetime, charFun (T.energyMomentum.diagonal x) p =
    ⟪x,T.translations.operator p x⟫_ℂ

theorem time_marginal (matchTime : ∀ (t : ℝ) (u : E), T.translations.operator (axisTime t) (J u) = J (Q.op 0 t u))
    (rep : SpectralIdentity T) (x : E) :
    (T.energyMomentum.diagonal (J x)).map YangMills.time = law B hs x := by
  apply Measure.ext_of_charFun
  funext t
  rw [axis_char,rep,matchTime,J.inner_map_map,time_representation B hs Q]

include hs in
set_option maxHeartbeats 600000 in
theorem projection_marginal (matchTime : ∀ (t : ℝ) (u : E), T.translations.operator (axisTime t) (J u) = J (Q.op 0 t u))
    (rep : SpectralIdentity T)
    (h : MeasurableSet s) (x : E) :
    T.energyMomentum.projection (YangMills.time ⁻¹' s) (J x) = J (band B s x) := by
  let U := T.energyMomentum.projection (YangMills.time ⁻¹' s)
  let P := band B s
  have m := time_measurable h
  have innerEq (y : E) : ⟪J y,U (J y)⟫_ℂ = ((‖P y‖^2 : ℝ):ℂ) := by
    rw [← show ((T.energyMomentum.diagonal (J y)).real (YangMills.time ⁻¹' s) : ℂ) =
        ⟪J y,U (J y)⟫_ℂ from T.energyMomentum.diagonalIdentity m (J y)]
    rw [Measure.real,← Measure.map_apply time_measurable h,time_marginal B hs T Q J matchTime rep,
      law_apply B hs y h,ENNReal.toReal_ofReal (sq_nonneg _)]
  have idem : U.comp U = U := (T.energyMomentum.intersection m m).trans
    (congrArg T.energyMomentum.projection (Set.inter_self _))
  have adj : U.adjoint = U := T.energyMomentum.selfAdjoint m
  have normEq (y : E) : ‖U (J y)‖^2 = ‖P y‖^2 := by
    have z := ContinuousLinearMap.adjoint_inner_right U (J y) (U (J y))
    rw [adj,← ContinuousLinearMap.comp_apply,idem,innerEq,inner_self_eq_norm_sq_to_K] at z
    exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans z.symm)
  have pp (y : E) : P (P y) = P y := by
    have a := band_inter B hs h h
    rw [Set.inter_self] at a
    exact DFunLike.congr_fun a y
  have fixed : U (J (P x)) = J (P x) := by
    have z : ‖J (P x) - U (J (P x))‖^2 = 0 := by
      rw [@norm_sub_sq ℂ _ _ _,innerEq,normEq,J.norm_map,pp]
      change ‖P x‖^2 - 2*((‖P x‖^2:ℝ):ℂ).re + ‖P x‖^2 = 0
      rw [Complex.ofReal_re]
      ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm
  have kill := normEq (x - P x)
  rw [map_sub P,pp,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at kill
  have zero := norm_eq_zero.mp (sq_eq_zero_iff.mp kill)
  rw [map_sub J,map_sub U,fixed] at zero
  exact sub_eq_zero.mp zero

end
end NativePisotInterface.Singular.Past.Wilson.Energy

#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.time_marginal
#print axioms NativePisotInterface.Singular.Past.Wilson.Energy.projection_marginal
