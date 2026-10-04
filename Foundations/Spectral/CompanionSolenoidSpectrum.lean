import Foundations.Spectral.CompanionSolenoidHaar
import Foundations.Substitutions.Geometry.SpectralUnitaryTransfer

/-! The actual Haar-L2 translation spectrum of the companion solenoid. -/
namespace Foundations.Spectral.CompanionSolenoid
open Foundations MeasureTheory Topology
open Foundations.Substitutions.Geometry
open Foundations.FiniteAdelicCarrier.Executable
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable def profile (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    SpectralProfile (Multiplicative ℝ) (Lp ℂ 2 (haar A)) where
  action t := Lp.compMeasurePreservingₗ ℂ (shift A D t.toAdd) (shift_measurePreserving A D t.toAdd)
  action_one := by
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shift A D 0) _ v = v
    have he : shift A D 0 = id := funext (translationFlow A D).zero_act
    simp only [he,Lp.compMeasurePreserving_id_apply]
  action_mul := by
    intro t s
    apply LinearMap.ext
    intro v
    change Lp.compMeasurePreserving (shift A D (t*s).toAdd) _ v =
      Lp.compMeasurePreserving (shift A D t.toAdd) _
        (Lp.compMeasurePreserving (shift A D s.toAdd) _ v)
    rw [← Lp.compMeasurePreserving_comp_apply]
    have he : shift A D (t*s).toAdd = shift A D s.toAdd ∘ shift A D t.toAdd := by
      funext x
      change shift A D (t.toAdd+s.toAdd) x = _
      rw [add_comm]
      exact (translationFlow A D).add_act _ _ _
    simp only [he]
  norm_preserving := by intro t v; exact Lp.norm_compMeasurePreserving v _

noncomputable def timeCharacter (α : ℝ) : Multiplicative ℝ →* ℂ where
  toFun t := circleCharacter α t.toAdd
  map_one' := by simp [circleCharacter]
  map_mul' t s :=
    Foundations.FlowSpectrum.circleCharacter_add_time α t.toAdd s.toAdd

theorem characterL2_eigenfunction (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A)
    (r : ℕ × (Fin n → ℤ)) :
    (profile A D).IsEigenfunction (characterL2 A (haar A) r) := by
  have ha : characterL2 A (haar A) r =ᵐ[haar A] character A r.1 r.2 :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (haar A) (characterContinuous A r)
  refine ⟨?_,timeCharacter (frequency A D r.1 r.2),?_,?_⟩
  · intro hz
    rw [hz] at ha
    have hzero := Lp.coeFn_zero ℂ 2 (haar A)
    have hbad : ∀ᵐ x ∂haar A, False := by
      filter_upwards [ha,hzero] with x hx hx0
      have hn := character_norm A r.1 r.2 x
      rw [← hx,hx0] at hn
      norm_num at hn
    obtain ⟨x,hx⟩ := hbad.exists
    exact hx
  · intro t
    simp [timeCharacter,circleCharacter,Complex.norm_exp]
  · intro t
    apply Lp.ext
    have ht := shift_measurePreserving A D t.toAdd
    have hcomp := ht.quasiMeasurePreserving.ae_eq ha
    have hleft := Lp.coeFn_compMeasurePreserving (characterL2 A (haar A) r) ht
    have hright := Lp.coeFn_smul (timeCharacter (frequency A D r.1 r.2) t)
      (characterL2 A (haar A) r)
    filter_upwards [hleft,hcomp,hright,ha] with x hl hc hr hv
    change Lp.compMeasurePreserving (shift A D t.toAdd) ht (characterL2 A (haar A) r) x = _
    rw [hl,hc,hr]
    change character A r.1 r.2 (shift A D t.toAdd x) =
      timeCharacter (frequency A D r.1 r.2) t * characterL2 A (haar A) r x
    rw [hv]
    exact character_eigenfunction A D r.1 r.2 t.toAdd x

theorem pureDiscrete (A : Matrix (Fin n) (Fin n) ℤ) (D : Direction A) :
    PureDiscreteSpectra (profile A D) := by
  have hd : Dense ((Submodule.span ℂ (Set.range (characterL2 A (haar A)))) : Set (Lp ℂ 2 (haar A))) := by
    rw [dense_iff_closure_eq]
    have h := span_charactersL2_dense A (haar A)
    simpa only [Submodule.topologicalClosure_coe,Submodule.top_coe] using congrArg SetLike.coe h
  apply hd.mono
  exact Submodule.span_mono (by rintro _ ⟨r,rfl⟩; exact characterL2_eigenfunction A D r)

end Foundations.Spectral.CompanionSolenoid
