import Implementation.Substitutions.SourceNeighborStored
import Foundations.Substitutions.Geometry.EncodedExactSearch

/-! Complete certificate enumeration supplements heuristic neighbor proposals.
The only admitted-domain condition is existence of an independently accepted
exact certificate. Every such finite rational certificate is found eventually. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

abbrev NeighborCertificateCode (p : ParrySourceParam) : Type :=
  ℕ × (Fin p.rel.length → Fin p.rel.length → ℚ) × List ℚ ×
    ℚ × ℚ × ℚ × ℚ × ℚ × ℕ × ℚ × List (NVert p.rel p.scan.N) × List ℚ

def neighborDataOfCode (p : ParrySourceParam) (code : NeighborCertificateCode p) : NeighborData p :=
  ⟨code.1, code.2.1, code.2.2.1, code.2.2.2.1, code.2.2.2.2.1, code.2.2.2.2.2.1, code.2.2.2.2.2.2.1, code.2.2.2.2.2.2.2.1, code.2.2.2.2.2.2.2.2.1, code.2.2.2.2.2.2.2.2.2.1, code.2.2.2.2.2.2.2.2.2.2.1, code.2.2.2.2.2.2.2.2.2.2.2⟩

def neighborCodeOfData {p : ParrySourceParam} (D : NeighborData p) : NeighborCertificateCode p :=
  (D.K, D.bnd, D.a, D.θ, D.ρ, D.Rb, D.Eb, D.Plow, D.B, D.s, D.Z, D.u)

theorem neighborDataOfCode_ofData {p : ParrySourceParam} (D : NeighborData p) :
    neighborDataOfCode p (neighborCodeOfData D) = D := by
  cases D
  rfl

/-- Exhaustive exact search; a settings limit has no noncoverage meaning. -/
def exhaustiveNeighborCertificate (p : ParrySourceParam) (settings : ℕ) :
    Option {D : NeighborData p // neighborCheck p D = true} :=
  (searchEncodedCertificate (fun code : NeighborCertificateCode p =>
    neighborCheck p (neighborDataOfCode p code)) settings).map fun checked =>
      ⟨neighborDataOfCode p checked.1, checked.2⟩

/-- Use checked cached/fast proposals first, then the complete certificate enumerator. -/
def neighborAcceptedAt (p : ParrySourceParam) (settings : ℕ) :
    Option {D : NeighborData p // neighborCheck p D = true} :=
  match executed : searchedAccepted p settings settings with
  | some (D, fromStore) =>
    some ⟨D, searchedAccepted_check_at p D fromStore settings settings executed⟩
  | none => exhaustiveNeighborCertificate p settings

/-- Complete over the method's own admitted domain, without a cutoff in the theorem. -/
theorem exhaustiveNeighborCertificate_eventually_complete (p : ParrySourceParam)
    (available : ∃ D : NeighborData p, neighborCheck p D = true) :
    ∃ N, ∀ settings, N ≤ settings →
      (exhaustiveNeighborCertificate p settings).isSome = true := by
  have coded : ∃ code : NeighborCertificateCode p,
      neighborCheck p (neighborDataOfCode p code) = true := by
    obtain ⟨D, accepted⟩ := available
    exact ⟨neighborCodeOfData D, by simpa only [neighborDataOfCode_ofData] using accepted⟩
  obtain ⟨N, hN⟩ := searchEncodedCertificate_eventually_complete
    (fun code : NeighborCertificateCode p => neighborCheck p (neighborDataOfCode p code)) coded
  exact ⟨N, fun settings hsettings => by
    simpa only [exhaustiveNeighborCertificate, Option.isSome_map] using hN settings hsettings⟩

/-- The combined accepted search retains complete finite availability. -/
theorem neighborAcceptedAt_eventually_complete (p : ParrySourceParam)
    (available : ∃ D : NeighborData p, neighborCheck p D = true) :
    ∃ N, ∀ settings, N ≤ settings → (neighborAcceptedAt p settings).isSome = true := by
  obtain ⟨N, hN⟩ := exhaustiveNeighborCertificate_eventually_complete p available
  refine ⟨N, fun settings hsettings => ?_⟩
  unfold neighborAcceptedAt
  split
  · rfl
  · exact hN settings hsettings

/-- An accepted result is always a checked exact certificate, regardless of its search route. -/
theorem neighborAcceptedAt_multiplicity_one (p : ParrySourceParam) (settings : ℕ)
    (D : {D : NeighborData p // neighborCheck p D = true})
    (_executed : neighborAcceptedAt p settings = some D) : pmult p = 1 :=
  pmult_eq_one_of_neighborCheck p D.1 D.2

/-- An actual produced certificate supplies multiplicity one for that same row. -/
theorem exhaustiveNeighborCertificate_multiplicity_one (p : ParrySourceParam)
    (settings : ℕ) (D : NeighborData p)
    (accepted : neighborCheck p D = true)
    (_executed : exhaustiveNeighborCertificate p settings = some ⟨D, accepted⟩) :
    pmult p = 1 :=
  pmult_eq_one_of_neighborCheck p D accepted

#print axioms exhaustiveNeighborCertificate_eventually_complete
end Implementation.Substitutions
