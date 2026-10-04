import Implementation.Substitutions.ParryArithmeticCarrier

/-! Coverage audit and the closed-cover part of the MT argument.
No density, local-finiteness, or geometric anchor claim is assumed by a
constructor. In particular label-zero descent is not arithmetic termination. -/
namespace Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.RauzyTiling
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.UnimodularSpecialization.GeometricRealization

abbrev ParryGammaIndex (p : ParrySourceParam) := {qb // qb ∈ parryGamma p}

def parryRelativePiece (p : ParrySourceParam) (qb : ParryGammaIndex p) :
    Set (parryRelativeMTTarget p) :=
  Subtype.val ⁻¹' translatedTile (parryMTPieces p qb.val.2)
    (parryGammaTranslation p qb.val.1)

def parryRelativeCover (p : ParrySourceParam) : Set (parryRelativeMTTarget p) :=
  ⋃ qb : ParryGammaIndex p, parryRelativePiece p qb

/-- Arithmetic source before the bounded Gamma window is imposed. Positivity
selects the source for a digit expansion, not a restriction on the target. -/
def parryPositiveLocalizedImages (p : ParrySourceParam) : Set (parryRelativeMTTarget p) :=
  {z | ∃ q : QCoordinateState p.1.length,
    q ∈ betaLocalizedReturnCarrier (parrySchema.basis () () p)
      (derivedSubstitution (parrySchema.at () ()) p) (finAlphabetTable p.scan.N) p.weight ∧
    0 ≤ (p.expanding () ()).value q ∧ z.val = parryGammaTranslation p q}

/- These three law-to-geometry statements are precisely the missing lemmas.
They are NOT hypotheses or fields of any public constructor. -/
def ParryAmbientPositiveLocalizedDensity : Prop :=
  ∀ p : ParrySourceParam, Dense (parryPositiveLocalizedImages p)

def ParryAmbientPositiveLocalizedRepresentation : Prop :=
  ∀ p : ParrySourceParam, parryPositiveLocalizedImages p ⊆ parryRelativeCover p

def ParryAmbientGammaLocalFiniteness : Prop :=
  ∀ p : ParrySourceParam, LocallyFinite (parryRelativePiece p)

theorem parryRelativePiece_compact (p : ParrySourceParam) (qb : ParryGammaIndex p) :
    IsCompact (parryRelativePiece p qb) := by
  have ht : IsCompact (translatedTile (parryMTPieces p qb.val.2)
      (parryGammaTranslation p qb.val.1)) := by
    have hc := (parryConclusionWitness p).certificate.mtSubtile_compact qb.val.2
    have hi := hc.image (show Continuous
      (fun x : parryMTTarget p => x+parryGammaTranslation p qb.val.1) from by fun_prop)
    convert hi using 1
    ext z
    change (∃ x ∈ parryMTPieces p qb.val.2,
      z = x+parryGammaTranslation p qb.val.1) ↔
      (∃ x ∈ parryMTPieces p qb.val.2, x+parryGammaTranslation p qb.val.1 = z)
    constructor <;> rintro ⟨x,hx,he⟩ <;> exact ⟨x,hx,he.symm⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' parryRelativePiece p qb =
      translatedTile (parryMTPieces p qb.val.2) (parryGammaTranslation p qb.val.1) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z,parryTranslatedPieces_subset_stableKernel p qb.val.1 qb.val.2 hz⟩,hz,rfl⟩
  rwa [he]

theorem parryRelativeCover_closed_of_locallyFinite (p : ParrySourceParam)
    (hlocal : LocallyFinite (parryRelativePiece p)) : IsClosed (parryRelativeCover p) :=
  hlocal.isClosed_iUnion (fun qb => (parryRelativePiece_compact p qb).isClosed)

/-- Topological final step only. The law-to-density and law-to-local-finiteness
proofs must be supplied as theorems, not inserted as constructor hypotheses. -/
theorem parryRelativeCover_eq_univ_of_dense_subset (p : ParrySourceParam)
    (hlocal : LocallyFinite (parryRelativePiece p))
    (S : Set (parryRelativeMTTarget p)) (hdense : Dense S)
    (hrepresented : S ⊆ parryRelativeCover p) : parryRelativeCover p = Set.univ := by
  exact Set.eq_univ_of_univ_subset (by
    rw [← hdense.closure_eq]
    exact closure_minimal hrepresented (parryRelativeCover_closed_of_locallyFinite p hlocal))

theorem parryMTGammaCoverage_iff_relativeCover : ParryMTGammaCoverage ↔
    ∀ p, parryRelativeCover p = Set.univ := by
  constructor
  · intro h p
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨qb,hqb,hz⟩ := h p z
    exact Set.mem_iUnion.mpr ⟨⟨qb,hqb⟩,hz⟩
  · intro h p z
    have hz : z ∈ parryRelativeCover p := by rw [h]; trivial
    obtain ⟨qb,hqb⟩ := Set.mem_iUnion.mp hz
    exact ⟨qb.val,qb.property,hqb⟩

/-- Exact assembly, not a claim that its three arithmetic premises have been
proved. In particular the representation premise is not label-zero descent. -/
theorem parryMTGammaCoverage_of_arithmetic
    (hdense : ParryAmbientPositiveLocalizedDensity)
    (hrepresented : ParryAmbientPositiveLocalizedRepresentation)
    (hlocal : ParryAmbientGammaLocalFiniteness) : ParryMTGammaCoverage := by
  apply parryMTGammaCoverage_iff_relativeCover.mpr
  intro p
  exact parryRelativeCover_eq_univ_of_dense_subset p (hlocal p)
    (parryPositiveLocalizedImages p) (hdense p) (hrepresented p)

def parryArithmeticPositiveImages (p : ParrySourceParam) : Set (parryArithmeticTarget p) :=
  Subtype.val ⁻¹' parryPositiveLocalizedImages p

def parryArithmeticPiece (p : ParrySourceParam) (qb : ParryGammaIndex p) :
    Set (parryArithmeticTarget p) := Subtype.val ⁻¹' parryRelativePiece p qb

def parryArithmeticCover (p : ParrySourceParam) : Set (parryArithmeticTarget p) :=
  ⋃ qb : ParryGammaIndex p, parryArithmeticPiece p qb

/-- B-grade density obligation, on the arithmetic closure only. -/
def ParryPositiveLocalizedDensity : Prop :=
  ∀ p : ParrySourceParam, Dense (parryArithmeticPositiveImages p)

def ParryPositiveLocalizedRepresentation : Prop :=
  ∀ p : ParrySourceParam, parryArithmeticPositiveImages p ⊆ parryArithmeticCover p

def ParryGammaLocalFiniteness : Prop :=
  ∀ p : ParrySourceParam, LocallyFinite (parryArithmeticPiece p)

def ParryArithmeticGammaCoverage : Prop :=
  ∀ p : ParrySourceParam, parryArithmeticCover p = Set.univ

theorem parryArithmeticPiece_compact (p : ParrySourceParam) (qb : ParryGammaIndex p) :
    IsCompact (parryArithmeticPiece p qb) :=
  (parryArithmeticClosure_closed p).isClosedEmbedding_subtypeVal.isCompact_preimage
    (parryRelativePiece_compact p qb)

theorem parryArithmeticCover_closed (p : ParrySourceParam)
    (hloc : LocallyFinite (parryArithmeticPiece p)) : IsClosed (parryArithmeticCover p) :=
  hloc.isClosed_iUnion (fun qb => (parryArithmeticPiece_compact p qb).isClosed)

theorem parryArithmeticGammaCoverage_of_arithmetic
    (hdense : ParryPositiveLocalizedDensity)
    (hrepresented : ParryPositiveLocalizedRepresentation)
    (hloc : ParryGammaLocalFiniteness) : ParryArithmeticGammaCoverage := by
  intro p
  apply Set.eq_univ_of_univ_subset
  rw [← (hdense p).closure_eq]
  exact closure_minimal (hrepresented p) (parryArithmeticCover_closed p (hloc p))

theorem parryMTGammaCoverage_of_arithmeticClosure
    (hcover : ParryArithmeticGammaCoverage)
    (hupgrade : ParryArithmeticAmbientUpgrade) : ParryMTGammaCoverage := by
  intro p z
  have hz : z ∈ parryArithmeticClosure p := by rw [hupgrade p]; trivial
  have hm : (⟨z,hz⟩ : parryArithmeticTarget p) ∈ parryArithmeticCover p := by
    rw [hcover p]; trivial
  obtain ⟨qb,hqb⟩ := Set.mem_iUnion.mp hm
  exact ⟨qb.val,qb.property,hqb⟩

end Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Spectral Foundations.Substitutions.Dynamics
open Foundations.FiniteAdelicCarrier.Executable

/-- For a singleton alphabet the lower-face anchor is the ENTIRE Gamma set.
It places no arithmetic zero or finite-expansion condition on the coordinate. -/
theorem parryGammaLowerFaces_one (σ : Substitution (Fin 1))
    (R : ExactPowerBasisRing) (AT : AlphabetTable (Fin 1)) (weight : Fin 1 → ZVector)
    (P : PerronData σ) (E : QNativeExpandingRealization R P AT weight) :
    parryGammaLowerFaces (by decide : 0 < 1) σ R AT weight P E =
      exactGammaStates R σ AT weight P E := by
  ext q
  simp only [parryGammaLowerFaces,Set.mem_setOf_eq]
  exact and_iff_left (Subsingleton.elim _ _)

end Foundations.Substitutions.ParryReturn
