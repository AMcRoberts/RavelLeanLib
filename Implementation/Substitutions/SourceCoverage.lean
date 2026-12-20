import Implementation.Substitutions.SourceArithmeticCarrier

/-! Coverage audit and the closed-cover part of the MT argument.
No density, local-finiteness, or geometric anchor claim is assumed by a
constructor. In particular label-zero descent is not arithmetic termination. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.RauzyTiling
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

abbrev SourceGammaIndex (p : SourceData) := {qb // qb ∈ sourceGamma p}

def sourceRelativePiece (p : SourceData) (qb : SourceGammaIndex p) :
    Set (sourceRelativeMTTarget p) :=
  Subtype.val ⁻¹' translatedTile (sourceMTPieces p qb.val.2)
    (sourceGammaTranslation p qb.val.1)

def sourceRelativeCover (p : SourceData) : Set (sourceRelativeMTTarget p) :=
  ⋃ qb : SourceGammaIndex p, sourceRelativePiece p qb

/-- Arithmetic source before the bounded Gamma window is imposed. Positivity
selects the source for a digit expansion, not a restriction on the target. -/
def sourcePositiveLocalizedImages (p : SourceData) : Set (sourceRelativeMTTarget p) :=
  {z | ∃ q : QCoordinateState p.rel.length,
    q ∈ betaLocalizedReturnCarrier p.ring p.sigma (finAlphabetTable p.N) p.weight ∧
    0 ≤ p.expanding.value q ∧ z.val = sourceGammaTranslation p q}

/- These three law-to-geometry statements are precisely the missing lemmas.
They are NOT hypotheses or fields of any public constructor. -/
def SourceAmbientPositiveLocalizedDensity : Prop :=
  ∀ p : SourceData, Dense (sourcePositiveLocalizedImages p)

def SourceAmbientPositiveLocalizedRepresentation : Prop :=
  ∀ p : SourceData, sourcePositiveLocalizedImages p ⊆ sourceRelativeCover p

def SourceAmbientGammaLocalFiniteness : Prop :=
  ∀ p : SourceData, LocallyFinite (sourceRelativePiece p)

theorem sourceRelativePiece_compact (p : SourceData) (qb : SourceGammaIndex p) :
    IsCompact (sourceRelativePiece p qb) := by
  have ht : IsCompact (translatedTile (sourceMTPieces p qb.val.2)
      (sourceGammaTranslation p qb.val.1)) := by
    have hc := sourceMTPieces_compact p qb.val.2
    have hi := hc.image (show Continuous
      (fun x : sourceMTTarget p => x+sourceGammaTranslation p qb.val.1) from by fun_prop)
    convert hi using 1
    ext z
    change (∃ x ∈ sourceMTPieces p qb.val.2,
      z = x+sourceGammaTranslation p qb.val.1) ↔
      (∃ x ∈ sourceMTPieces p qb.val.2, x+sourceGammaTranslation p qb.val.1 = z)
    constructor <;> rintro ⟨x,hx,he⟩ <;> exact ⟨x,hx,he.symm⟩
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : Subtype.val '' sourceRelativePiece p qb =
      translatedTile (sourceMTPieces p qb.val.2) (sourceGammaTranslation p qb.val.1) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z,sourceTranslatedPieces_subset_stableKernel p qb.val.1 qb.val.2 hz⟩,hz,rfl⟩
  rwa [he]

theorem sourceRelativeCover_closed_of_locallyFinite (p : SourceData)
    (hlocal : LocallyFinite (sourceRelativePiece p)) : IsClosed (sourceRelativeCover p) :=
  hlocal.isClosed_iUnion (fun qb => (sourceRelativePiece_compact p qb).isClosed)

/-- Topological final step only. The law-to-density and law-to-local-finiteness
proofs must be supplied as theorems, not inserted as constructor hypotheses. -/
theorem sourceRelativeCover_eq_univ_of_dense_subset (p : SourceData)
    (hlocal : LocallyFinite (sourceRelativePiece p))
    (S : Set (sourceRelativeMTTarget p)) (hdense : Dense S)
    (hrepresented : S ⊆ sourceRelativeCover p) : sourceRelativeCover p = Set.univ := by
  exact Set.eq_univ_of_univ_subset (by
    rw [← hdense.closure_eq]
    exact closure_minimal hrepresented (sourceRelativeCover_closed_of_locallyFinite p hlocal))

theorem sourceMTGammaCoverage_iff_relativeCover : SourceMTGammaCoverage ↔
    ∀ p, sourceRelativeCover p = Set.univ := by
  constructor
  · intro h p
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨qb,hqb,hz⟩ := h p z
    exact Set.mem_iUnion.mpr ⟨⟨qb,hqb⟩,hz⟩
  · intro h p z
    have hz : z ∈ sourceRelativeCover p := by rw [h]; trivial
    obtain ⟨qb,hqb⟩ := Set.mem_iUnion.mp hz
    exact ⟨qb.val,qb.property,hqb⟩

/-- Exact assembly, not a claim that its three arithmetic premises have been
proved. In particular the representation premise is not label-zero descent. -/
theorem sourceMTGammaCoverage_of_arithmetic
    (hdense : SourceAmbientPositiveLocalizedDensity)
    (hrepresented : SourceAmbientPositiveLocalizedRepresentation)
    (hlocal : SourceAmbientGammaLocalFiniteness) : SourceMTGammaCoverage := by
  apply sourceMTGammaCoverage_iff_relativeCover.mpr
  intro p
  exact sourceRelativeCover_eq_univ_of_dense_subset p (hlocal p)
    (sourcePositiveLocalizedImages p) (hdense p) (hrepresented p)

def sourceArithmeticPositiveImages (p : SourceData) : Set (sourceArithmeticTarget p) :=
  Subtype.val ⁻¹' sourcePositiveLocalizedImages p

def sourceArithmeticPiece (p : SourceData) (qb : SourceGammaIndex p) :
    Set (sourceArithmeticTarget p) := Subtype.val ⁻¹' sourceRelativePiece p qb

def sourceArithmeticCover (p : SourceData) : Set (sourceArithmeticTarget p) :=
  ⋃ qb : SourceGammaIndex p, sourceArithmeticPiece p qb

/-- B-grade density obligation, on the arithmetic closure only. -/
def SourcePositiveLocalizedDensity : Prop :=
  ∀ p : SourceData, Dense (sourceArithmeticPositiveImages p)

def SourcePositiveLocalizedRepresentation : Prop :=
  ∀ p : SourceData, sourceArithmeticPositiveImages p ⊆ sourceArithmeticCover p

def SourceGammaLocalFiniteness : Prop :=
  ∀ p : SourceData, LocallyFinite (sourceArithmeticPiece p)

def SourceArithmeticGammaCoverage : Prop :=
  ∀ p : SourceData, sourceArithmeticCover p = Set.univ

theorem sourceArithmeticPiece_compact (p : SourceData) (qb : SourceGammaIndex p) :
    IsCompact (sourceArithmeticPiece p qb) :=
  (sourceArithmeticClosure_closed p).isClosedEmbedding_subtypeVal.isCompact_preimage
    (sourceRelativePiece_compact p qb)

theorem sourceArithmeticCover_closed (p : SourceData)
    (hloc : LocallyFinite (sourceArithmeticPiece p)) : IsClosed (sourceArithmeticCover p) :=
  hloc.isClosed_iUnion (fun qb => (sourceArithmeticPiece_compact p qb).isClosed)

theorem sourceArithmeticGammaCoverage_of_arithmetic
    (hdense : SourcePositiveLocalizedDensity)
    (hrepresented : SourcePositiveLocalizedRepresentation)
    (hloc : SourceGammaLocalFiniteness) : SourceArithmeticGammaCoverage := by
  intro p
  apply Set.eq_univ_of_univ_subset
  rw [← (hdense p).closure_eq]
  exact closure_minimal (hrepresented p) (sourceArithmeticCover_closed p (hloc p))

theorem sourceMTGammaCoverage_of_arithmeticClosure
    (hcover : SourceArithmeticGammaCoverage)
    (hupgrade : SourceArithmeticAmbientUpgrade) : SourceMTGammaCoverage := by
  intro p z
  have hz : z ∈ sourceArithmeticClosure p := by rw [hupgrade p]; trivial
  have hm : (⟨z,hz⟩ : sourceArithmeticTarget p) ∈ sourceArithmeticCover p := by
    rw [hcover p]; trivial
  obtain ⟨qb,hqb⟩ := Set.mem_iUnion.mp hm
  exact ⟨qb.val,qb.property,hqb⟩

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

