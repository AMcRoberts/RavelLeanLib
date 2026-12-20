import Implementation.Substitutions.SourceLawCapabilityAudit
import Implementation.Substitutions.SourceTilingInstance

/-!
# The broad Parry compact model

The physical Rauzy/Parry model for a general (possibly non-unit) row is not the full
companion solenoid.  The existing self-replicating tiling already supplies the correct
adelic ambient group `PT p × ℝ` and the diagonal return-lattice embedding

`q ↦ (pγ p q, pv p q)`.

This file packages the quotient by that *actual* diagonal lattice for every Parry source.
No alphabet-size, degree-one, unit, or vanishing-unit-part hypothesis occurs here.

The two load-bearing geometric properties are inherited from `SelfReplicatingTiling`:

* the diagonal subgroup is discrete (an explicit packing radius exists), and
* it is cocompact (a compact set meets every diagonal coset).

Thus this is the non-narrow target on which the general configuration conjugacy has to be
constructed.  The companion-solenoid target remains a useful specialization, not the definition
of the general physical model.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Implementation.Substitutions

/-- The full relative representation space together with physical position. -/
abbrev SourceAmbient (p : ParrySourceParam) : Type := PT p × ℝ

/-- The exact diagonal return-vector embedding already carried by the Parry tiling data. -/
noncomputable def sourceDiagonal (p : ParrySourceParam) : PQ p →+ SourceAmbient p :=
  (sourceTiling p).g

@[simp] theorem sourceDiagonal_apply (p : ParrySourceParam) (q : PQ p) :
    sourceDiagonal p q = (pγ p q, pv p q) := rfl

/-- The diagonal return lattice in the general adelic-times-real ambient group. -/
noncomputable def sourceDiagonalLattice (p : ParrySourceParam) : AddSubgroup (SourceAmbient p) :=
  (sourceDiagonal p).range

/-- The canonical compact-model quotient for a general Parry row. -/
abbrev SourceCompactModel (p : ParrySourceParam) : Type :=
  SourceAmbient p ⧸ sourceDiagonalLattice p

/-- The diagonal map is an honest embedding, not merely a homomorphism with an assumed kernel. -/
theorem sourceDiagonal_injective (p : ParrySourceParam) :
    Function.Injective (sourceDiagonal p) := by
  intro q r hqr
  apply pγ_injective p
  have h := congrArg Prod.fst hqr
  simpa using h

/-- Exact quotient invariance under a return-lattice translation. -/
theorem sourceCompactModel_mk_add_diagonal (p : ParrySourceParam)
    (x : SourceAmbient p) (q : PQ p) :
    QuotientAddGroup.mk' (sourceDiagonalLattice p) (x + sourceDiagonal p q) =
      QuotientAddGroup.mk' (sourceDiagonalLattice p) x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have hmem : sourceDiagonal p q ∈ sourceDiagonalLattice p := ⟨q, rfl⟩
  simpa [sourceDiagonalLattice] using hmem

/-- The already-proved packing-radius statement, exposed for the broad diagonal target. -/
theorem sourceDiagonal_exists_packing_radius (p : ParrySourceParam) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : PQ p, q ≠ 0 →
      ∀ x ∈ Metric.ball (0 : PT p) r ×ˢ Set.Ioo (-r) r,
        x + sourceDiagonal p q ∉ Metric.ball (0 : PT p) r ×ˢ Set.Ioo (-r) r := by
  simpa [sourceDiagonal] using (sourceTiling p).exists_packing_radius

/-- The already-proved cocompactness statement, exposed for the broad diagonal target. -/
theorem sourceDiagonal_exists_cocompact (p : ParrySourceParam) :
    ∃ C : Set (SourceAmbient p), IsCompact C ∧
      ∀ y : SourceAmbient p, ∃ q : PQ p, y - sourceDiagonal p q ∈ C := by
  simpa [sourceDiagonal] using (sourceTiling p).exists_cocompact

/-- The Perron-unit length carried by the distinguished tile.  Dividing model heights by
this positive number converts the self-replicating-tiling normalization to the physical
normalization in which tile `0` has length one. -/
noncomputable def sourcePhysicalScale (p : ParrySourceParam) : ℝ :=
  (p.perronData () ()).omega_dual ⟨0, p.scan_pos⟩

theorem sourcePhysicalScale_pos (p : ParrySourceParam) : 0 < sourcePhysicalScale p :=
  (p.perronData () ()).omega_dual_pos ⟨0, p.scan_pos⟩

theorem sourcePhysicalScale_ne_zero (p : ParrySourceParam) : sourcePhysicalScale p ≠ 0 :=
  (sourcePhysicalScale_pos p).ne'

/-- Multiplicative conversion from Perron-window units to normalized physical length. -/
noncomputable def sourceWindowToPhysicalScale (p : ParrySourceParam) : ℝ :=
  (sourcePhysicalScale p)⁻¹

theorem sourceWindowToPhysicalScale_pos (p : ParrySourceParam) :
    0 < sourceWindowToPhysicalScale p :=
  inv_pos.mpr (sourcePhysicalScale_pos p)

/-- Physical translation on the broad quotient.  The ambient real coordinate is measured in
Perron units, so physical time `t` advances it by `sourcePhysicalScale p * t`. -/
noncomputable def sourceCompactModelFlow (p : ParrySourceParam) : RealFlow (SourceCompactModel p) where
  act t := Quotient.map (fun y : SourceAmbient p =>
      ((0, sourcePhysicalScale p * t) : SourceAmbient p) + y) (by
    intro x y hxy
    have hmk :
        QuotientAddGroup.mk' (sourceDiagonalLattice p) x =
          QuotientAddGroup.mk' (sourceDiagonalLattice p) y :=
      Quotient.sound hxy
    have hsub : x - y ∈ sourceDiagonalLattice p :=
      QuotientAddGroup.eq_iff_sub_mem.mp hmk
    apply Quotient.exact
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    convert hsub using 1 <;> abel)
  zero_act := by
    intro x
    induction x using Quotient.inductionOn with
    | h y =>
      change QuotientAddGroup.mk' (sourceDiagonalLattice p)
          (((0, sourcePhysicalScale p * 0) : SourceAmbient p) + y) =
        QuotientAddGroup.mk' (sourceDiagonalLattice p) y
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hz :
          (((0, sourcePhysicalScale p * 0) : SourceAmbient p) + y) - y = 0 := by
        ext <;> simp
      rw [hz]
      exact (sourceDiagonalLattice p).zero_mem
  add_act := by
    intro s t x
    induction x using Quotient.inductionOn with
    | h y =>
      change Quotient.mk _ (((0, sourcePhysicalScale p * (s + t)) : SourceAmbient p) + y) =
        Quotient.mk _ (((0, sourcePhysicalScale p * s) : SourceAmbient p) +
          (((0, sourcePhysicalScale p * t) : SourceAmbient p) + y))
      congr 1
      ext <;> simp [mul_add, add_assoc]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

namespace Implementation.Substitutions.SourceCoordinates

open Foundations Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
open Foundations.FiniteAdelicCarrier.Executable

/-- Every source produced by a covered law carries the correct general diagonal quotient data.
This is deliberately stronger in scope than the old singleton/full-solenoid specialization. -/
theorem coveredLaw_broadCompactModel
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ p : ParrySourceParam, p.rel = rel ∧
      Function.Injective (sourceDiagonal p) ∧
      (∃ r : ℝ, 0 < r ∧ ∀ q : PQ p, q ≠ 0 →
        ∀ x ∈ Metric.ball (0 : PT p) r ×ˢ Set.Ioo (-r) r,
          x + sourceDiagonal p q ∉ Metric.ball (0 : PT p) r ×ˢ Set.Ioo (-r) r) ∧
      (∃ C : Set (SourceAmbient p), IsCompact C ∧
        ∀ y : SourceAmbient p, ∃ q : PQ p, y - sourceDiagonal p q ∈ C) := by
  obtain ⟨p, hp, _, _, _⟩ :=
    coveredLaw_downstream_spectral_arguments provided hcover rel hrel
  exact ⟨p, hp, sourceDiagonal_injective p,
    sourceDiagonal_exists_packing_radius p, sourceDiagonal_exists_cocompact p⟩

/-- Eventual availability of the broad compact target for an arbitrary supplied law.
The theorem is classification-blind: the incoming law is checked once against the method's checked
source predicate.  Row execution below that boundary consumes only producer sufficiency data. -/
theorem coveredLaw_eventually_broadCompactModel
    (provided : Law) (hcover : ParrySourceParam.Covers provided)
    (rel : List ℤ) (hrel : provided rel) :
    ∃ N, ∀ M, N ≤ M →
      ∃ (inv : BetaInverseArtifact ⟨rel.length, rel.map Neg.neg⟩)
        (hinv : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ = .ok inv)
        (C : GreedyBoundCertificate rel) (hc : C.check = true),
          classifyRelation rel M = .certified C hc ∧
          let p := ParrySourceParam.ofCertified rel inv hinv C hc
          Function.Injective (sourceDiagonal p) ∧
          (∃ K : Set (SourceAmbient p), IsCompact K ∧
            ∀ y : SourceAmbient p, ∃ q : PQ p, y - sourceDiagonal p q ∈ K) := by
  have hsource := hcover rel hrel
  obtain ⟨inv, hinv, C0, hc0⟩ := hsource
  obtain ⟨N, hN⟩ := sourceLaw_eventually_certified rel ⟨inv, hinv, C0, hc0⟩
  refine ⟨N, fun M hM => ?_⟩
  obtain ⟨C, hc, hclass⟩ := hN M hM
  let p := ParrySourceParam.ofCertified rel inv hinv C hc
  exact ⟨inv, hinv, C, hc, hclass, sourceDiagonal_injective p,
    sourceDiagonal_exists_cocompact p⟩

end Implementation.Substitutions.SourceCoordinates
