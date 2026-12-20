import Implementation.Substitutions.SourceReturnTransport
import Foundations.Substitutions.Dynamics.RealizedSeams

/-! The checked source word supplies a CONNECTED graph of explicitly native
return-admissible zero-separation seeds. This does not say all seeds are seams,
that the coincidence-reaching relation is transitive, or that a trap meets it. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open SourcePairReturn

theorem source_shared_predecessor_realizes_seam (p : SourceData) (a b : Fin p.N)
    (shared : SharedLeftNeighbour (returnTestWord p) a b) :
    (⟨p.sigma⟩ : PisotSpec.Subst p.N).RealOverlap p.domain.β
      p.perronData.omega_dual (a,b,0) := by
  apply PisotSpec.Subst.realOverlap_seam_of_shared_predecessor
    ⟨p.sigma⟩ p.domain.β p.perronData.omega_dual p.perronData.omega_dual_pos
    p.returnDepth ⟨0,p.N_pos⟩ a b
  simpa only [PisotSpec.Subst.iter_eq_wordSubstitution,returnTestWord] using shared

theorem source_realized_seam_connectivity (p : SourceData) (a b : Fin p.N) :
    Relation.EqvGen (fun c d =>
      (⟨p.sigma⟩ : PisotSpec.Subst p.N).RealOverlap p.domain.β
        p.perronData.omega_dual (c,d,0)) a b := by
  have connected := (returnTestWord_certificate p).2 a b
  induction connected with
  | rel a b h => exact Relation.EqvGen.rel _ _ (source_shared_predecessor_realizes_seam p a b h)
  | refl a => exact Relation.EqvGen.refl a
  | symm a b _ ih => exact Relation.EqvGen.symm a b ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans a b c ih1 ih2

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
