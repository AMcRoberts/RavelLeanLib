import Implementation.Substitutions.SourcePairReturnCarrier
import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration
import Foundations.Substitutions.Dynamics.SurvivalMass

/-!
# Geometric history mass on the uniform exact paired carrier

The state remains the exact Q(beta) state, with its source witnesses and all
adic observations. The scalar below measures its Archimedean overlap cell;
it does not replace that state, nor assert a Haar partition of internal tiles.
No equal-length/footprint surrogate is used for coincidence.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
namespace SourcePairReturn

open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
open Foundations.FiniteAdelicCarrier.Executable

private abbrev G := PairedOccurrenceEnumeration.SubstitutionData
private abbrev S := PairedOccurrenceEnumeration.PairState

/-- The same physical observation for every source; the original sigma is used. -/
noncomputable def intervalGeometry (p : SourceData) : G (Fin p.N) ℝ :=
  ⟨p.domain.β, p.sigma, p.perronData.omega_dual⟩

noncomputable def intervalState (p : SourceData) (s : State p) : S (Fin p.N) ℝ :=
  ⟨s.plus, s.minus, 0, p.expanding.value s.displacement⟩

theorem interval_overlap_iff (p : SourceData) (s : State p) :
    PairedOccurrenceEnumeration.InteriorOverlap (intervalGeometry p) (intervalState p s) ↔
      Overlap s := by
  simp only [PairedOccurrenceEnumeration.InteriorOverlap, intervalGeometry, intervalState,
    Overlap, zero_add]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem expanding_zero_iff (p : SourceData)
    (q : Fin p.rel.length → ℚ) :
    p.expanding.value q = 0 ↔ q = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := source_value_scale_ne_zero p
    rw [he] at h
    have hz := (mul_eq_zero.mp h).resolve_left hc
    exact p.evaluation_rat_injective q hz
  · intro h
    rw [h, map_zero]

theorem interval_coincident_iff (p : SourceData) (s : State p) :
    PairedOccurrenceEnumeration.Coincident (intervalState p s) ↔ Coincident s := by
  change (s.plus = s.minus ∧ 0 = p.expanding.value s.displacement) ↔
    (s.plus = s.minus ∧ s.displacement = 0)
  rw [eq_comm (a := (0 : ℝ)), expanding_zero_iff]

/-- The physical cell of an EXISTING exact indexed child, before moving its
plus origin back to zero. Both prefix addresses remain the original digits. -/
noncomputable def indexedCell (p : SourceData) (s : State p) (ij : pE p × pE p) :
    S (Fin p.N) ℝ :=
  ⟨pletter p ij.1, pletter p ij.2,
    p.expanding.value (digitQ p ((pL p).get ij.1)),
    p.domain.β * p.expanding.value s.displacement +
      p.expanding.value (digitQ p ((pL p).get ij.2))⟩

theorem indexedCell_normalise (p : SourceData) (s : State p) (ij : pE p × pE p) :
    PairedOccurrenceEnumeration.normalise (indexedCell p s ij) =
      intervalState p (child p s ij) := by
  unfold PairedOccurrenceEnumeration.normalise PairedOccurrenceEnumeration.separation
  dsimp only [indexedCell, intervalState]
  congr 1
  exact (child_physical p s ij).symm

theorem indexedCell_coincident_iff (p : SourceData) (s : State p) (ij : pE p × pE p) :
    PairedOccurrenceEnumeration.Coincident (indexedCell p s ij) ↔ Coincident (child p s ij) := by
  have hn (t : S (Fin p.N) ℝ) :
      PairedOccurrenceEnumeration.Coincident (PairedOccurrenceEnumeration.normalise t) ↔
        PairedOccurrenceEnumeration.Coincident t := by
    unfold PairedOccurrenceEnumeration.Coincident PairedOccurrenceEnumeration.normalise
      PairedOccurrenceEnumeration.separation
    constructor
    · rintro ⟨h, he⟩
      exact ⟨h, (sub_eq_zero.mp he.symm).symm⟩
    · rintro ⟨h, he⟩
      exact ⟨h, (sub_eq_zero.mpr he.symm).symm⟩
  rw [← hn, indexedCell_normalise, interval_coincident_iff]

theorem interval_lengths (p : SourceData) (a : Fin p.N) :
    PairedOccurrenceEnumeration.wordLength p.perronData.omega_dual (p.sigma a) =
      p.domain.β * p.perronData.omega_dual a := by
  have hw (w : List (Fin p.N)) :
      PairedOccurrenceEnumeration.wordLength p.perronData.omega_dual w =
        (w.map p.perronData.omega_dual).sum := by
    induction w with
    | nil => rfl
    | cons a w ih => simp [PairedOccurrenceEnumeration.wordLength, ih]
  rw [hw, sigma_letters_omega_dual_sum p.sigma p.perronData, p.lam_eq]

noncomputable def overlapMass (p : SourceData) (s : State p) : ℝ :=
  PairedOccurrenceEnumeration.stateMass (intervalGeometry p) (intervalState p s)

theorem overlapMass_nonneg (p : SourceData) (s : State p) : 0 ≤ overlapMass p s :=
  le_max_left _ _

theorem overlapMass_positive (p : SourceData) (s : State p) (h : Overlap s) :
    0 < overlapMass p s :=
  PairedOccurrenceEnumeration.overlap_mass_positive (intervalGeometry p)
    p.perronData.omega_dual_pos _ ((interval_overlap_iff p s).2 h)

/-- Complete local occurrence indices, including multiplicities and ALL
coincidence exits, carry exactly the inflated parent mass. -/
theorem indexed_mass_conservation (p : SourceData) (s : State p) :
    ((PairedOccurrenceEnumeration.overlappingChildren (intervalGeometry p)
      (intervalState p s)).map
        (fun e => PairedOccurrenceEnumeration.stateMass (intervalGeometry p) e.2)).sum =
      p.domain.β * overlapMass p s := by
  exact PairedOccurrenceEnumeration.enumerated_child_mass (intervalGeometry p)
    (fun a => (p.perronData.omega_dual_pos a).le)
    (by change 0 ≤ p.domain.β; have := p.domain.one_lt; linarith) (interval_lengths p) _

theorem indexed_children_nonempty (p : SourceData) (s : State p) (h : Overlap s) :
    PairedOccurrenceEnumeration.overlappingChildren (intervalGeometry p)
      (intervalState p s) ≠ [] := by
  exact PairedOccurrenceEnumeration.enumerated_children_nonempty (intervalGeometry p)
    p.perronData.omega_dual_pos (by change 0 < p.domain.β; have := p.domain.one_lt; linarith)
    (interval_lengths p) _ ((interval_overlap_iff p s).2 h)

/-- Positive mass loss for ANY proposed class that omits one actual indexed
overlap child. This is not a proof that a closed class must omit a child. -/
theorem indexed_mass_strict_of_exit (p : SourceData) (s : State p)
    (t : S (Fin p.N) ℝ) (j k : ℕ) (keep : S (Fin p.N) ℝ → Bool)
    (edge : ((j,k),t) ∈ PairedOccurrenceEnumeration.overlappingChildren
      (intervalGeometry p) (intervalState p s)) (exit : keep t = false) :
    PairedOccurrenceEnumeration.retainedMass (intervalGeometry p) (intervalState p s) keep <
      p.domain.β * overlapMass p s := by
  exact PairedOccurrenceEnumeration.retained_mass_strict_of_rejected_child
    (intervalGeometry p) p.perronData.omega_dual_pos
    (by change 0 ≤ p.domain.β; have := p.domain.one_lt; linarith) (interval_lengths p) _ t j k keep edge exit

/-- A full closed class conserves normalized mass. This equality is the exact
obstruction to obtaining strict drift from contraction alone. -/
theorem indexed_mass_full_iff_closed (p : SourceData) (s : State p)
    (keep : S (Fin p.N) ℝ → Bool) :
    PairedOccurrenceEnumeration.retainedMass (intervalGeometry p) (intervalState p s) keep =
      p.domain.β * overlapMass p s ↔
    ∀ j k t, ((j,k),t) ∈ PairedOccurrenceEnumeration.overlappingChildren
      (intervalGeometry p) (intervalState p s) → keep t = true := by
  exact PairedOccurrenceEnumeration.retained_mass_full_iff_all_children
    (intervalGeometry p) p.perronData.omega_dual_pos
    (by change 0 ≤ p.domain.β; have := p.domain.one_lt; linarith) (interval_lengths p) _ keep

noncomputable def retainedFraction (p : SourceData) (s : State p)
    (keep : S (Fin p.N) ℝ → Bool) : ℝ :=
  PairedOccurrenceEnumeration.retainedMass (intervalGeometry p) (intervalState p s) keep /
    (p.domain.β * overlapMass p s)

theorem retainedFraction_le_one (p : SourceData) (s : State p) (hs : Overlap s)
    (keep : S (Fin p.N) ℝ → Bool) : retainedFraction p s keep ≤ 1 := by
  have hβ : 0 < p.domain.β := lt_trans zero_lt_one p.domain.one_lt
  have hd := mul_pos hβ (overlapMass_positive p s hs)
  apply (div_le_one hd).2
  have balance := PairedOccurrenceEnumeration.retained_mass_plus_rejected_mass
    (intervalGeometry p) (fun a => (p.perronData.omega_dual_pos a).le)
    hβ.le (interval_lengths p) (intervalState p s) keep
  have nonnegative : 0 ≤ PairedOccurrenceEnumeration.rejectedMass
      (intervalGeometry p) (intervalState p s) keep := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact le_max_left _ _
  change _ ≤ p.domain.β * overlapMass p s
  change _ + _ = p.domain.β * overlapMass p s at balance
  linarith

theorem retainedFraction_strict_of_exit (p : SourceData) (s : State p) (hs : Overlap s)
    (t : S (Fin p.N) ℝ) (j k : ℕ) (keep : S (Fin p.N) ℝ → Bool)
    (edge : ((j,k),t) ∈ PairedOccurrenceEnumeration.overlappingChildren
      (intervalGeometry p) (intervalState p s)) (exit : keep t = false) :
    retainedFraction p s keep < 1 := by
  have hd := mul_pos (lt_trans zero_lt_one p.domain.one_lt) (overlapMass_positive p s hs)
  exact (div_lt_one hd).2 (indexed_mass_strict_of_exit p s t j k keep edge exit)

theorem retainedFraction_eq_one_iff_closed (p : SourceData) (s : State p) (hs : Overlap s)
    (keep : S (Fin p.N) ℝ → Bool) :
    retainedFraction p s keep = 1 ↔
      ∀ j k t, ((j,k),t) ∈ PairedOccurrenceEnumeration.overlappingChildren
        (intervalGeometry p) (intervalState p s) → keep t = true := by
  have hd := mul_pos (lt_trans zero_lt_one p.domain.one_lt) (overlapMass_positive p s hs)
  unfold retainedFraction
  rw [div_eq_one_iff_eq hd.ne']
  exact indexed_mass_full_iff_closed p s keep

end SourcePairReturn
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
