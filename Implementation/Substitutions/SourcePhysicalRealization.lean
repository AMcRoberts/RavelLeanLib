import Implementation.Substitutions.SourceLawPhysicalSpectrum
import Implementation.Substitutions.SourcePresentation
import Foundations.Substitutions.Geometry.PhysicalRealization

/-! # Default configuration: the physical realization of the row's solenoid

For a row of multiplicity one (`pmult p = 1`), the generic realization of the companion solenoid in
the physical tiling space of the derived substitution is transported, by the explicit physical
conversion scale, into the row's own `PhysicalTiling p`.  The result is a `PhysicalRealizationData`,
from which the general consumer derives the measure, the spectral factor, pure discrete spectrum
and completeness of the eigenfunctions of physical translation.

Everything is determined by the row's matrix (companion), its word order (derived substitution),
and the multiplicity-one hypothesis; the scale of the return lattice is `N = 1`. -/
namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions Foundations.Spectral
open Foundations.Substitutions.Geometry Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open MeasureTheory Foundations.Spectral.RationalLyapunov

namespace GenericTiling
open Foundations.Substitutions.Geometry.PhysicalWordRealization
end GenericTiling

variable (p : ParrySourceParam)

/-- The generic configuration space of the row's presentation and Perron lengths. -/
abbrev GenConfig :=
  PhysicalWordRealization.Configuration (sourcePresentation p).subst (sourceTiling p).w

/-- The generic physical tiling space of the row's presentation and Perron lengths. -/
abbrev GenTiling :=
  PhysicalWordRealization.PhysicalTiling (sourcePresentation p).subst (sourceTiling p).w

theorem sourcePresentation_subst (c : Fin p.scan.N) :
    (sourcePresentation p).subst c = derivedSubstitution (parrySchema.at () ()) p c :=
  (sourceTiling p).stepPresentation_subst (finAlphabetTable p.scan.N)
    (derivedSubstitution (parrySchema.at () ()) p) (fun _ => rfl) (fun _ => rfl)
    (source_pv_digit p) c

theorem sourceValueScale_eq_physicalScale : sourceValueScale p = sourcePhysicalScale p := by
  have h0 := (p.expanding () ()).letter ⟨0, p.scan_pos⟩
  change (p.expanding () ()).value (wvec p ⟨0, p.scan_pos⟩) =
    (p.perronData () ()).omega_dual ⟨0, p.scan_pos⟩ at h0
  rw [wvec_zero, source_value_scale] at h0
  have hev : realEvaluation p.domain.β (fun i => ((qone p.rel i : ℚ) : ℝ)) = 1 := by
    unfold realEvaluation
    rw [Finset.sum_eq_single (⟨0, p.pos⟩ : Fin p.1.length)]
    · simp [qone]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [qone, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hev, mul_one] at h0
  exact h0

/-- Scale the endpoints of a generic configuration into the row's physical units. -/
noncomputable def toSourceConfig (C : GenConfig p) : TilingConfiguration p where
  label := C.label
  endpoint i := sourceWindowToPhysicalScale p * C.endpoint i
  increasing := fun i j h =>
    mul_lt_mul_of_pos_left (C.increasing h) (sourceWindowToPhysicalScale_pos p)
  length_eq i := by
    rw [C.length_eq i, mul_add, tileLength_eq_windowToPhysicalScale_mul_omega_dual]
    rfl
  covers x := by
    have hs : sourceWindowToPhysicalScale p * sourcePhysicalScale p = 1 :=
      inv_mul_cancel₀ (sourcePhysicalScale_ne_zero p)
    obtain ⟨i, h1, h2⟩ := C.covers (sourcePhysicalScale p * x)
    refine ⟨i, ?_, ?_⟩
    · calc sourceWindowToPhysicalScale p * C.endpoint i
          ≤ sourceWindowToPhysicalScale p * (sourcePhysicalScale p * x) :=
            mul_le_mul_of_nonneg_left h1 (sourceWindowToPhysicalScale_pos p).le
        _ = x := by rw [← mul_assoc, hs, one_mul]
    · calc x = sourceWindowToPhysicalScale p * (sourcePhysicalScale p * x) := by
            rw [← mul_assoc, hs, one_mul]
        _ < sourceWindowToPhysicalScale p * C.endpoint (i + 1) :=
            mul_lt_mul_of_pos_left h2 (sourceWindowToPhysicalScale_pos p)
  legal i n := by
    have e : (sourcePresentation p).subst = derivedSubstitution (parrySchema.at () ()) p :=
      funext (sourcePresentation_subst p)
    have hl : PhysicalWordRealization.LegalWord (derivedSubstitution (parrySchema.at () ()) p)
        ((List.range n).map fun j : ℕ => C.label (i + (j : ℤ))) := e ▸ C.legal i n
    have hmap : ∀ (L : List ℕ) (f : ℤ → Fin p.scan.N),
        List.map f (do let a ← L; pure (a : ℤ)) = List.map (fun j : ℕ => f (j : ℤ)) L := by
      intro L f
      induction L with
      | nil => rfl
      | cons a t ih => simp_all
    obtain ⟨d, a, hd⟩ := hl
    refine ⟨d, a, ?_⟩
    rw [hmap]
    exact hd

theorem tileSet_toSourceConfig (C : GenConfig p) :
    tileSet p (toSourceConfig p C) =
      (fun r : ℝ × Fin p.scan.N => (sourceWindowToPhysicalScale p * r.1, r.2)) ''
        PhysicalWordRealization.tileSet C := by
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(C.endpoint i, C.label i), ⟨i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-- The conversion of generic physical tilings into the row's physical tilings. -/
noncomputable def toSourceTiling : GenTiling p → PhysicalTiling p :=
  Quotient.map (toSourceConfig p) (by
    intro C D h
    change tileSet p (toSourceConfig p C) = tileSet p (toSourceConfig p D)
    rw [tileSet_toSourceConfig, tileSet_toSourceConfig]
    exact congrArg _ h)

theorem toSourceConfig_continuous : Continuous (toSourceConfig p) := by
  apply continuous_induced_rng.2
  have hc : Continuous (fun C : GenConfig p => (C.label, C.endpoint)) := continuous_induced_dom
  have hl := continuous_fst.comp hc
  have he := continuous_snd.comp hc
  exact hl.prodMk (continuous_pi fun i =>
    continuous_const.mul ((continuous_apply i).comp he))

theorem toSourceTiling_continuous : Continuous (toSourceTiling p) := by
  apply continuous_quot_map _ (toSourceConfig_continuous p)
  intro C D h
  change tileSet p (toSourceConfig p C) = tileSet p (toSourceConfig p D)
  rw [tileSet_toSourceConfig, tileSet_toSourceConfig]
  exact congrArg _ h

/-- Physical translation at rate `sourcePhysicalScale` in the generic space is physical translation
in the row's units. -/
theorem toSourceTiling_flow (t : ℝ) (X : GenTiling p) :
    (physicalTilingFlow p).act t (toSourceTiling p X) =
      toSourceTiling p (PhysicalWordRealization.physicalTranslate (sourcePhysicalScale p * t) X) := by
  induction X using Quotient.inductionOn with
  | h C =>
    apply congrArg (Quotient.mk _)
    apply TilingConfiguration.ext
    · rfl
    · funext i
      have hs : sourceWindowToPhysicalScale p * sourcePhysicalScale p = 1 :=
        inv_mul_cancel₀ (sourcePhysicalScale_ne_zero p)
      change sourceWindowToPhysicalScale p * C.endpoint i + t =
        sourceWindowToPhysicalScale p * (C.endpoint i + sourcePhysicalScale p * t)
      rw [mul_add, ← mul_assoc, hs, one_mul]

theorem source_hdir (t : ℝ) :
    (sourceSolenoidPresentation p).real (t • (direction p).vector) =
      ((0 : PT p), sourcePhysicalScale p * t) := by
  show sourceRealHom p (t • (direction p).vector) = _
  rw [source_real_direction p t, ← sourceValueScale_eq_physicalScale]
  exact Prod.ext rfl (by simp [sourceScale])

/-- **The default physical realization**: for a multiplicity-one row, the companion solenoid
realizes the row's physical tiling space, measurably and equivariantly. -/
noncomputable def sourcePhysicalRealizationData (h : pmult p = 1) : PhysicalRealizationData p :=
  let G := (sourceSolenoidPresentation p).physicalRealizationOfGenericOne (sourcePresentation p)
    (source_dense_pγ p) (source_genericDegree_eq_one_of_pmult p h) (direction p)
    (sourcePhysicalScale p) (source_hdir p)
  { realize := fun x => toSourceTiling p (G.realize x)
    measurable := (toSourceTiling_continuous p).measurable.comp G.measurable
    flow_measurable := fun t => (physicalTranslate_continuous p t).measurable
    translation := fun t => by
      filter_upwards [G.translation t] with x hx
      change toSourceTiling p (G.realize ((flow p).act t x)) =
        (physicalTilingFlow p).act t (toSourceTiling p (G.realize x))
      rw [toSourceTiling_flow]
      exact congrArg (toSourceTiling p) hx }

/-- **Physical spectral component of a multiplicity-one row.** -/
noncomputable def physicalComponentOfMultiplicityOne (h : pmult p = 1) :
    PhysicalSpectrumComponent p :=
  (sourcePhysicalRealizationData p h).spectrumComponent

/-- **Pure discrete spectrum of physical translation** for every multiplicity-one row, with the
transported character family complete: derived, with no assumption on the spectrum. -/
theorem physical_pureDiscrete_of_multiplicityOne (h : pmult p = 1) :
    PureDiscreteSpectra (physicalComponentOfMultiplicityOne p h).profile :=
  (physicalComponentOfMultiplicityOne p h).pureDiscrete

theorem physical_eigenfunctions_complete_of_multiplicityOne (h : pmult p = 1) :
    (Submodule.span ℂ (Set.range (physicalComponentOfMultiplicityOne p h).eigenfunction)
      ).topologicalClosure = ⊤ :=
  (physicalComponentOfMultiplicityOne p h).eigenfunctions_complete

#print axioms sourcePhysicalRealizationData
#print axioms physical_pureDiscrete_of_multiplicityOne
#print axioms physical_eigenfunctions_complete_of_multiplicityOne

end Implementation.Substitutions.SourceCoordinates
