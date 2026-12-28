import research.CausalCylinderLawLimit
import research.CausalCylinderVacuumSpectrum

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology YangMills
open scoped Classical ENNReal NNReal InnerProductSpace
noncomputable section

variable {H : HilbertSpace} (T : TranslationAction H) (v : H.carrier)

def region := Metric.ball (0 : Spacetime) 1
theorem region_meas : MeasurableSet region := measurableSet_ball
theorem region_finite : volume region ≠ ∞ := measure_ball_lt_top.ne
def size := volume.real region
theorem size_pos : 0 < size :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Spacetime) one_pos).ne' region_finite

def speed (n : ℕ) : ℝ := (n:ℝ)+1
theorem speed_pos (n : ℕ) : 0 < speed n := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos

def packet (n : ℕ) : Spacetime → H.carrier :=
  region.indicator (fun x => T.operator (speed n • x) v)

theorem packet_mem (n : ℕ) : MemLp (packet T v n) 2 volume := by
  have cont : Continuous (fun x : Spacetime => T.operator (speed n • x) v) :=
    (T.stronglyContinuous v).comp (show Continuous (fun x : Spacetime => speed n • x) by fun_prop)
  refine (memLp_indicator_const 2 region_meas ‖v‖ (Or.inr region_finite)).of_le
    (cont.aestronglyMeasurable.indicator region_meas) ?_
  filter_upwards with x
  unfold packet
  by_cases h : x ∈ region
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,T.unitary,norm_norm]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,norm_zero,norm_zero]

def state (n : ℕ) := (packet_mem T v n).toLp (packet T v n)

def sample (n : ℕ) := momentum (speed n)⁻¹ (state T v n)
instance finite_sample (n : ℕ) : IsFiniteMeasure (sample T v n) := momentumFinite _ _

def reading (a : Spacetime) := ⟪v,T.operator a v⟫_ℂ

theorem common_shift (a x : Spacetime) (n : ℕ) :
    ⟪T.operator (speed n • x) v,T.operator (speed n • (x + (speed n)⁻¹ • a)) v⟫_ℂ =
      reading T v a := by
  rw [smul_add,smul_inv_smul₀ (speed_pos n).ne',← T.add,ContinuousLinearMap.comp_apply]
  exact (Connected.shiftIso T _).inner_map_map v (T.operator a v)

theorem sample_char (a : Spacetime) (n : ℕ) :
    charFun (sample T v n) a =
      ∫ x in region, region.indicator (fun _ => reading T v a) (x + (speed n)⁻¹ • a) := by
  let d := (speed n)⁻¹ • a
  have m := (measurePreserving_add_right (volume : Measure Spacetime) d).quasiMeasurePreserving
  have eq : ∀ᵐ x ∂volume, state T v n x = packet T v n x := (packet_mem T v n).coeFn_toLp
  rw [sample,momentum_char,L2.inner_def,← integral_indicator region_meas]
  apply integral_congr_ae
  filter_upwards [shift_ae d (state T v n),eq,m.ae eq] with x tr hx hy
  change ⟪state T v n x, translate d (state T v n) x⟫_ℂ = _
  rw [tr,hx,hy,packet]
  by_cases h : x ∈ region
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    by_cases k : x+d ∈ region
    · rw [Set.indicator_of_mem k,Set.indicator_of_mem k]
      exact common_shift T v a x n
    rw [Set.indicator_of_notMem k,Set.indicator_of_notMem k,inner_zero_right]
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,inner_zero_left]

theorem sample_limit (a : Spacetime) :
    Tendsto (fun n => charFun (sample T v n) a) atTop (𝓝 ((size:ℂ) * reading T v a)) := by
  have exactVal : (∫ _ in region, reading T v a) = (size:ℂ)*reading T v a := by
    rw [setIntegral_const,Complex.real_smul]
    rfl
  simp only [sample_char,← exactVal]
  have fin : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr region_finite⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖reading T v a‖) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact ((measurable_const.indicator region_meas).comp
      (measurable_id.add measurable_const)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    exact norm_indicator_le_norm_self _ _
  filter_upwards [ae_restrict_mem region_meas] with x hx
  have up : Tendsto speed atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have lim : Tendsto (fun n => x + (speed n)⁻¹ • a) atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero,Pi.inv_apply] using (up.inv_tendsto_atTop.smul_const a).const_add x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually (Metric.isOpen_ball.mem_nhds hx)] with n hn
  exact (Set.indicator_of_mem (show x + (speed n)⁻¹ • a ∈ region from hn) (fun _ => reading T v a)).symm


theorem sample_total (n : ℕ) :
    (sample T v n).real Set.univ = size * ‖v‖^2 := by
  have h := sample_char T v 0 n
  simp only [smul_zero,add_zero,charFun_zero] at h
  have val : (∫ x in region,region.indicator (fun _ => reading T v 0) x) =
      ∫ _ in region, reading T v 0 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem region_meas] with x hx
    exact Set.indicator_of_mem hx _
  rw [val,setIntegral_const,Complex.real_smul,reading,T.identity,
    ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow]
  exact h

theorem exists_law :
    ∃ μ : Measure Spacetime, IsFiniteMeasure μ ∧ ∀ a, charFun μ a = reading T v a := by
  by_cases zero : v = 0
  · subst v
    exact ⟨0,inferInstance,fun a => by simp [reading]⟩
  have cont : Continuous (fun a => (size:ℂ) * reading T v a) :=
    (continuous_const.inner (T.stronglyContinuous v)).const_mul _
  obtain ⟨μ,fin,rep⟩ := limit_measure (sample T v) _ cont.continuousAt
    (mul_pos size_pos (sq_pos_of_pos (norm_pos_iff.mpr zero))) (sample_total T v) (sample_limit T v)
  let w : ℝ≥0 := ⟨size⁻¹,(inv_pos.mpr size_pos).le⟩
  refine ⟨w • μ,inferInstance,fun a => ?_⟩
  rw [weighted_char,rep,← mul_assoc,← Complex.ofReal_mul]
  change ((size⁻¹ * size : ℝ) : ℂ) * _ = _
  rw [inv_mul_cancel₀ size_pos.ne',Complex.ofReal_one,one_mul]

def law : Measure Spacetime := (exists_law T v).choose
instance finite_law : IsFiniteMeasure (law T v) := (exists_law T v).choose_spec.1
theorem representation (a : Spacetime) :
    charFun (law T v) a = ⟪v,T.operator a v⟫_ℂ := (exists_law T v).choose_spec.2 a

theorem total : (law T v).real Set.univ = ‖v‖^2 := by
  have h := representation T v 0
  rw [charFun_zero,T.identity,ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_pow _ _).symm)

#print axioms sample_limit
#print axioms representation

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

