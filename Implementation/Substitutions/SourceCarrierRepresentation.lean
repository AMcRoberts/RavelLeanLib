import Implementation.Substitutions.SourceMTRealization

/-!
# The full exact adelic representation of a general source

Constructs the existing carrier-parametric MT representation directly from
`SourceData`. Both the stable power-basis factor and the β-primary local factors
realize the same exact weight address. No Parry conclusion certificate is used.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions Foundations.Spectral
open Foundations.WordSubstitution Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization

noncomputable def sourceMTRepresentation (p : SourceData) :
    QNativeCarrierMTRepresentation (betaFamily p.ring) p.perronData
      (finAlphabetTable p.N) p.weight p.weightTransport (betaLocal p.ring) where
  stable := weightedPowerBasisStableFactor p.domain p.law p.rel0_neg_ne
    (finAlphabetTable p.N) p.sigma p.weight p.weightTransport
  localField := betaLocalFactor p.ring p.pos p.rel0_neg_ne
  qImage_bounded b := sourceMTPoint_image_bounded p b

noncomputable def sourceMTProper (p : SourceData) :
    ProperExactQAffineRealization p.sigma (finAlphabetTable p.N) (sourceMTTarget p) :=
  (sourceMTRepresentation p).proper (betaFamily p.ring) p.perronData
    (finAlphabetTable p.N) p.weight p.weightTransport

@[simp] theorem sourceMTProper_point (p : SourceData) (x : StrandLattice (Fin p.N)) :
    (sourceMTProper p).exact.point x = sourceMTPoint p x := rfl

@[simp] theorem sourceMTProper_subtile (p : SourceData) (b : Fin p.N) :
    (sourceMTProper p).subtile b = sourceMTPieces p b := rfl

theorem sourceMTGIFS (p : SourceData) (b : Fin p.N) :
    sourceMTPieces p b = (sourceMTProper p).completedRHS b :=
  (sourceMTProper p).subtile_eq_completedRHS b

theorem sourceMTBranch (p : SourceData) (e : PrefixSuffixStep (Fin p.N))
    (he : e ∈ (finAlphabetTable p.N).steps p.sigma) :
    (sourceMTProper p).exact.affine e '' sourceMTPieces p e.parent ⊆
      sourceMTPieces p e.letter := by
  intro z hz
  rw [sourceMTGIFS]
  right
  exact ((sourceMTProper p).mem_completedBranchUnion_incoming_iff e.letter z).2
    ⟨e, he, rfl, hz⟩

#print axioms sourceMTGIFS
end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
