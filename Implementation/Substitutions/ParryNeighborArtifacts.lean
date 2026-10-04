import Implementation.Substitutions.ParryNeighborExamples

/-! Persistable exact witnesses. Decoding checks alphabet indices; mathematical
acceptance remains entirely the responsibility of the general `neighborCheck`.
No proposal search is executed when checking a stored artifact. -/
namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.Substitutions.Geometry.UnimodularSpecialization.MinervinoThuswaldnerBridge

structure NeighborArtifact where
  K : ℕ
  bnd : List (List ℚ)
  a : List ℚ
  theta : ℚ
  rho : ℚ
  Rb : ℚ
  Eb : ℚ
  Plow : ℚ
  B : ℕ
  s : ℚ
  vertices : List (List ℚ × ℕ × ℕ)
  u : List ℚ
  deriving Repr

def NeighborArtifact.decode (A : NeighborArtifact) (p : ParrySourceParam) : Option (NeighborData p) := do
  let Z ← A.vertices.mapM fun v =>
    if hb : v.2.1 < p.scan.N then
      if hb' : v.2.2 < p.scan.N then
        some (fun i : Fin p.rel.length => v.1.getD i.val 0,
          (⟨v.2.1,hb⟩ : Fin p.scan.N), (⟨v.2.2,hb'⟩ : Fin p.scan.N))
      else none
    else none
  return ⟨A.K,(fun i j => (A.bnd.getD i.val []).getD j.val 0),A.a,
    A.theta,A.rho,A.Rb,A.Eb,A.Plow,A.B,A.s,Z,A.u⟩

end Implementation.Substitutions
