import Implementation.Substitutions.SourceSolenoidPresentation
import Implementation.Substitutions.SourceTilingBlock
import Implementation.Substitutions.SourceUpgradeConjecture
import Foundations.Substitutions.Geometry.StepPresentation
import Foundations.Substitutions.Geometry.MultipleTiling

/-! # Default configuration: presentation, density, and multiplicity one

The word order of the default configuration is the order of the derived substitution's
prefix–suffix step table: `sourcePresentation` is the generic `stepPresentation` applied to it.
Density of `γ(Q)` is the proved density of the arithmetic images, and multiplicity one
(`pmult p = 1`) is exactly generic degree one. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Foundations.Spectral.BetaPrimary
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (p : ParrySourceParam)

/-- The value of a word's prefix weight is the sum of the Perron lengths of its letters. -/
theorem source_value_word (w : List (Fin p.scan.N)) :
    (p.expanding () ()).value
        (rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight w)) =
      (w.map (p.perronData () ()).omega_dual).sum := by
  induction w with
  | nil =>
    have : rationalizeZVector p.1.length (wordPowerBasisVector p.1.length p.weight []) = 0 := by
      funext i; simp [rationalizeZVector, zcoeff, zzero]
    rw [this, map_zero]; rfl
  | cons a t ih =>
    rw [wordPowerBasisVector_cons, rationalizeZVector_zadd', rationalizeZVector_znormalize,
      map_add, ih, List.map_cons, List.sum_cons]
    congr 1
    exact (p.expanding () ()).letter a

theorem source_pv_digit (i : pE p) :
    (sourceTiling p).v ((sourceTiling p).dq i) =
      ((((pL p).get i).pre).map (sourceTiling p).w).sum := by
  change (p.expanding () ()).value (digitQ p ((pL p).get i)) = _
  exact source_value_word p _

/-- **The default word order**: the presentation read from the derived substitution's steps. -/
noncomputable def sourcePresentation : (sourceTiling p).Presentation :=
  (sourceTiling p).stepPresentation (finAlphabetTable p.scan.N)
    (derivedSubstitution (parrySchema.at () ()) p)
    (fun _ => rfl) (fun _ => rfl) (source_pv_digit p)

/-- The arithmetic images are exactly the range of `γ`. -/
theorem source_range_pγ : Set.range (pγ p) = sourceArithmeticImages p := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, q.property, rfl⟩
  · rintro ⟨q, hq, hz⟩
    exact ⟨⟨q, hq⟩, Subtype.ext hz.symm⟩

theorem source_dense_pγ : Dense (Set.range (pγ p)) := by
  rw [source_range_pγ]; exact sourceRelativeImagesDense p

/-- Multiplicity one is generic degree one. -/
theorem source_genericDegree_eq_one_of_pmult (h : pmult p = 1) :
    (sourceTiling p).genericDegree = 1 := by
  have hex : ∃ y, y ∈ (sourceTiling p).Off := (sourceTiling p).exists_off
  have h1 : (sourceTiling p).degree hex.choose = 1 := by
    unfold pmult at h
    rwa [dif_pos hex] at h
  exact ((sourceTiling p).degree_eq_of_off _ _ (sourceTiling p).exists_off.choose_spec
    hex.choose_spec).trans h1

/-- **Null overlaps for the default configuration**, derived from multiplicity one. -/
theorem source_overlap_null (h : pmult p = 1) (μ : MeasureTheory.Measure (PT p))
    [μ.IsAddHaarMeasure] :
    ∀ q ∈ (sourceTiling p).Gam, ∀ q' ∈ (sourceTiling p).Gam, q ≠ q' →
      μ ((sourceTiling p).gamTile q ∩ (sourceTiling p).gamTile q') = 0 :=
  (sourceTiling p).overlap_null_of_generic_one (sourcePresentation p) (source_dense_pγ p)
    (source_genericDegree_eq_one_of_pmult p h) μ

/-- **Default configuration, exact + null form.**  For a row of multiplicity one, Haar-almost
every point of the row's companion solenoid realizes a tiling of the line whose finite runs are
legal words of the derived substitution. -/
theorem source_solenoid_ae_tiling_and_legal (h : pmult p = 1) :
    ∀ᵐ x ∂CompanionSolenoid.haar (sourceCompanion p),
      (∀ t : ℝ, ∃ r ∈ (sourceTiling p).compactTileSet ((sourceSolenoidPresentation p).ρ x),
        t ∈ (sourceTiling p).tileInterval r) ∧
      (∀ r ∈ (sourceTiling p).compactTileSet ((sourceSolenoidPresentation p).ρ x),
        ∀ r' ∈ (sourceTiling p).compactTileSet ((sourceSolenoidPresentation p).ρ x), r ≠ r' →
        Disjoint ((sourceTiling p).tileInterval r) ((sourceTiling p).tileInterval r')) ∧
      ∀ (I : (sourceTiling p).IndexedRun
          ((sourceTiling p).compactTileSet ((sourceSolenoidPresentation p).ρ x))) (i : ℤ) (n : ℕ),
        (sourcePresentation p).Legal ((List.range n).map fun m : ℕ => I.label (i + (m : ℤ))) :=
  (sourceSolenoidPresentation p).ae_tiling_and_legal_of_generic_one (sourcePresentation p)
    (source_dense_pγ p) (source_genericDegree_eq_one_of_pmult p h)

#print axioms sourcePresentation
#print axioms source_overlap_null
#print axioms source_solenoid_ae_tiling_and_legal

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
