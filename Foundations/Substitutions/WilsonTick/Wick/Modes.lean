/-
Adapted from OpenAI-YM-20261028, YM/TraceExtension/Wick/PolynomialField.lean
revision 6acbcb6b04eb916f590d29b184ba7ce511b603bb, Apache-2.0 (see LICENSE and NOTICE).
Modified for RavelLeanLib. Polar integration and products directly on ChallengeSpec modes and tracks.
-/
import ChallengeSpec
import Foundations.Substitutions.WilsonTick.Wick.Radial

noncomputable section
namespace Foundations.Substitutions.WilsonTick.Wick
open YangMills YangMills.Hierarchy Set Filter Function Metric MeasureTheory Measure
open scoped Topology BigOperators NNReal ENNReal Classical

variable (L : YangMills.Hierarchy.Mode)
abbrev S2 := sphere (0:Space) 1
def angular := ∫ p:S2, L.numerator p ∂(volume (α:=Space)).toSphere

private def wheel := homeomorphUnitSphereProd Space
private abbrev radius (p : Ioi (0:ℝ)) := p.val
private def radial (s x : ℝ) :=
    1 / (2*freq L.mass x) * freq L.mass x ^ L.timeOrder * x^L.spatialOrder * Real.exp (-s*freq L.mass x)

private lemma turning : MeasurePreserving wheel
    ((volume (α:=Space)).comap Subtype.val) ((volume (α:=Space)).toSphere.prod (volumeIoiPow 2)) := by
    convert MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd (volume (α:=Space)) using 1
    · rfl
    rw [show Module.finrank ℝ Space=3 from finrank_euclideanSpace_fin]
private lemma revolve (s) (p : S2) (v : Ioi (0:ℝ)) : L.kernel s (wheel.symm (p,v)) = L.numerator p * radial L s v.val := by
    have he : ‖p.val‖=1 := by simp
    change L.kernel s (v.val • p.val) = _
    unfold YangMills.Hierarchy.Mode.kernel radial freq; dsimp only; rw [L.homogeneous _ _ v.property,norm_smul,Real.norm_of_nonneg (le_of_lt v.property), he, mul_one]; ring
private lemma swing (s : ℝ) (p : ({0}ᶜ:Set Space)) :
    L.kernel s p=L.numerator (wheel p).fst * radial L s (wheel p).2 := by
    rw [← revolve L s _ _,Prod.eta,Homeomorph.symm_apply_apply]
private lemma rays (s : ℝ) (x : Ioi (0:ℝ)) :
    Real.toNNReal ((x:ℝ)^2) • radial L s x = (2:ℝ)⁻¹ * stream L.mass L.spatialOrder L.timeOrder s x := by
    have hv : 0<x.val := x.property
    rw [NNReal.smul_def, Real.coe_toNNReal _ (by positivity),smul_eq_mul]; unfold radial stream
    have he := freq_pos L.mass hv; field_simp; ring
private lemma rad_int (s : ℝ) (hp : 0<s) : Integrable (radial L s ∘ Subtype.val) (volumeIoiPow 2) := by
    unfold volumeIoiPow ENNReal.ofReal
    apply (integrable_withDensity_iff_integrable_smul (μ:=(volume (α:=ℝ)).comap Subtype.val) (f:=fun x:Ioi (0:ℝ)=>Real.toNNReal (x.val^2)) (by fun_prop)).mpr
    have hv := integrableOn_iff_comap_subtypeVal measurableSet_Ioi |>.1 (((stream_int _ _ _ _ hp) : IntegrableOn (stream L.mass L.spatialOrder L.timeOrder s) _ _).const_mul (2:ℝ)⁻¹)
    exact hv.congr (ae_of_all _ fun x=> (rays L s x).symm)
lemma field_int (s : ℝ) (hp : 0<s) : Integrable (L.kernel s) := by
    have hc : MeasurableSet ({0}ᶜ:Set Space):= (measurableSet_singleton _).compl
    let f : S2→ℝ:= fun p=>L.numerator p.val
    have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
    have hv : Integrable f (volume (α:=Space)).toSphere := (show Continuous f from L.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← restrict_compl_singleton (μ:=volume) (0:Space),← IntegrableOn, integrableOn_iff_comap_subtypeVal hc]
    exact ((turning.integrable_comp_emb wheel.measurableEmbedding).2 (hv.mul_prod (rad_int L s hp))).congr (ae_of_all _ fun u=> (swing L s u).symm)
lemma field_value (s : ℝ) : (∫ p : Space,L.kernel s p)=angular L*(2:ℝ)⁻¹ * moment L.mass L.spatialOrder L.timeOrder s := by
    let f : S2→ℝ:= L.numerator ∘ Subtype.val
    calc
       _ = ∫ p : ({0}ᶜ:Set Space), L.kernel s p ∂volume.comap Subtype.val := by rw [integral_subtype_comap]; simp ; measurability
       _ = ∫ p : S2 × Ioi (0:ℝ), f p.1 * radial L s p.2 ∂(volume (α:=Space)).toSphere.prod (volumeIoiPow 2) := by
           apply Eq.trans _ (turning.integral_comp wheel.measurableEmbedding _); apply integral_congr_ae; exact ae_of_all _ (swing L s)
       _ = _ := by
           rw [integral_prod_mul f (fun x:Ioi (0:ℝ)=> radial L s x)]
           change angular L * _ = _; rw [mul_assoc]; congr 1
           unfold volumeIoiPow ENNReal.ofReal
           rw [integral_withDensity_eq_integral_smul]
           · simp_rw [rays]; rw [integral_const_mul, integral_subtype_comap measurableSet_Ioi]; rfl
           exact (measurable_subtype_coe.pow_const _).real_toNNReal

variable (W : YangMills.Hierarchy.Track)
lemma moments_expand : Expands (fun s => ∏ i, ∫ p, (W.modes i).kernel s p) := by
    let f i := fun s:ℝ=> ∫ p, (W.modes i).kernel s p
    have he (i : Fin W.n) : Expands (f i) := by
        let m := W.modes i
        rw [show f i=(angular m*(2:ℝ)⁻¹) • (moment (m.mass:ℝ) m.spatialOrder m.timeOrder) from funext (fun s=> field_value m s)]; exact Expands.scale (moment_expands _ _ _) _
    have hv (x : Finset (Fin W.n)) : Expands (∏ i ∈ x,f i) := by
        induction x using Finset.induction_on with
        | empty=> rw [Finset.prod_empty]; exact own one_board
        | insert i s h ih=> rw [Finset.prod_insert h]; exact (he i).mult ih
    convert hv Finset.univ using 1; ext p; rw [Finset.prod_apply]

end Foundations.Substitutions.WilsonTick.Wick
