import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency
open MeasureTheory Filter Topology FourierTransform SchwartzMap
open scoped Classical Real ENNReal InnerProductSpace
noncomputable section
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

local notation "L" => Lp V 2 (volume : Measure E)

def translate (a : E) : L →+ L :=
  Lp.compMeasurePreserving (fun x => x+a) (measurePreserving_add_right volume a)

omit [InnerProductSpace ℂ V] [CompleteSpace V] in
theorem shift_ae (a : E) (f : L) :
    ∀ᵐ x ∂volume, translate a f x = f (x+a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume a)

omit [CompleteSpace V] in
theorem shift_schwartz (a : E) (f : 𝓢(E,V)) :
    translate a (f.toLp 2) = (compSubConstCLM ℂ (-a) f).toLp 2 := by
  apply Lp.ext
  have h := (measurePreserving_add_right (volume : Measure E) a).quasiMeasurePreserving
  filter_upwards [shift_ae a (f.toLp 2), (compSubConstCLM ℂ (-a) f).coeFn_toLp 2,
    h.ae (p := fun x => f.toLp 2 volume x = f x) (f.coeFn_toLp 2 volume)] with x hx he ha
  rw [hx,he,compSubConstCLM_apply,sub_neg_eq_add]
  exact ha

def phase (a x : E) : ℂ := Real.fourierChar ⟪a,x⟫_ℝ

theorem phase_schwartz (a : E) (f : 𝓢(E,V)) :
    ∀ᵐ x ∂volume, 𝓕 (translate a (f.toLp 2 volume)) x = phase a x • 𝓕 (f.toLp 2 volume) x := by
  rw [shift_schwartz,toLp_fourier_eq,toLp_fourier_eq]
  filter_upwards [(𝓕 (compSubConstCLM ℂ (-a) f)).coeFn_toLp 2 volume, (𝓕 f).coeFn_toLp 2 volume] with x hx hy
  rw [hx,hy]
  have eq : ⇑(compSubConstCLM ℂ (-a) f) = (⇑f ∘ fun y => y+a) := by
    funext y
    rw [compSubConstCLM_apply,sub_neg_eq_add]
    rfl
  change 𝓕 (⇑(compSubConstCLM ℂ (-a) f)) x = _
  rw [eq]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ E) (⇑f) a) x

theorem phase_shift (a : E) (f : L) :
    ∀ᵐ x ∂volume, 𝓕 (translate a f) x = phase a x • 𝓕 f x := by
  have dense : DenseRange (fun g : 𝓢(E,V) => g.toLp 2 (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (dense f)
  choose g hg using hu
  have gl : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 f) := lim.congr fun n => (hg n).symm
  have cont : Continuous (translate a : L → L) :=
    (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume a)).continuous
  have ft : Continuous (fun y : L => 𝓕 y) := (Lp.fourierTransformₗᵢ E V).continuous
  have first := ((ft.comp cont).tendsto f).comp gl
  have second := (ft.tendsto f).comp gl
  obtain ⟨r,hr,p⟩ := (tendstoInMeasure_of_tendsto_Lp first).exists_seq_tendsto_ae
  obtain ⟨s,hs,q⟩ := (tendstoInMeasure_of_tendsto_Lp
    (second.comp hr.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [p,q,ae_all_iff.mpr (fun n => phase_schwartz a (g n))] with x px qx hx
  exact tendsto_nhds_unique (px.comp hs.tendsto_atTop)
    ((qx.const_smul (phase a x)).congr fun n => (hx (r (s n))).symm)


def densityLaw (f : L) : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal (‖𝓕 f x‖^2))

instance densityFinite (f : L) : IsFiniteMeasure (densityLaw f) where
  measure_univ_lt_top := by
    rw [densityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
    have mem : MemLp ((fun x : E => 𝓕 f x)) (↑(2:ℕ)) volume := by
      rw [Nat.cast_ofNat]
      exact Lp.memLp _
    have h := mem.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable h.1
      (Eventually.of_forall fun _ => sq_nonneg _)).mpr h)

theorem density_char (a : E) (f : L) :
    charFun (densityLaw f) ((2*Real.pi) • a) = ⟪f,translate a f⟫_ℂ := by
  have meas : AEMeasurable (fun x => ENNReal.ofReal (‖𝓕 f x‖^2)) volume :=
    ((Lp.aestronglyMeasurable (𝓕 f)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  rw [charFun_apply,densityLaw,integral_withDensity_eq_integral_toReal_smul₀ meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phase_shift a f] with x hx
  have square (v : V) : ⟪v,v⟫_ℂ = ((‖v‖^2:ℝ):ℂ) :=
    (inner_self_eq_norm_sq_to_K v).trans (Complex.ofReal_pow _ _).symm
  rw [hx,real_inner_smul_right,inner_smul_right,square,
    ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,
    real_inner_comm a x,phase,Real.fourierChar_apply,mul_comm]

def momentum (c : ℝ) (f : L) : Measure E :=
  (densityLaw f).map (fun x => (2*Real.pi*c) • x)

instance momentumFinite (c : ℝ) (f : L) : IsFiniteMeasure (momentum c f) := by
  unfold momentum
  infer_instance

theorem momentum_char (a : E) (c : ℝ) (f : L) :
    charFun (momentum c f) a = ⟪f,translate (c • a) f⟫_ℂ := by
  rw [momentum,charFun_map_smul,mul_smul,density_char]

theorem momentum_mass (c : ℝ) (f : L) : (momentum c f).real Set.univ = ‖f‖^2 := by
  have h := momentum_char (0:E) c f
  have z : translate 0 f = f := by
    apply Lp.ext
    filter_upwards [shift_ae 0 f] with x hx
    rwa [add_zero] at hx
  rw [charFun_zero,smul_zero,z,inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (h.trans (Complex.ofReal_pow _ _).symm)

#print axioms momentum_char

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Frequency

