import Implementation.Substitutions.SourceNeighborFast

/-! Emit the exact accepted `NeighborData` of one relation as a persistable artifact.
Explicit invocation only: `lake env lean --run ParryNeighborStoreGen.lean c0 c1 ...`.
Nothing here is trusted: a stored artifact is only ever used after `neighborCheck`. -/


open Implementation.Substitutions Foundations.Substitutions Foundations.FiniteAdelicCarrier.Executable in
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge in
def main (args : List String) : IO Unit := do
  let rel := args.filterMap String.toInt?
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => IO.println s!"ARTIFACT {rel} none (no inverse)"
  | .ok inv =>
    match classifyRelationFromInverse rel inv 24 with
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      match neighborCandidateFast p 4000 60 with
      | some D =>
        if neighborCheck p D then
          IO.println s!"ARTIFACT {rel} accepted {(NeighborArtifact.encode D).toTokens}"
        else IO.println s!"ARTIFACT {rel} rejected"
      | none => IO.println s!"ARTIFACT {rel} none (no candidate)"
    | _ => IO.println s!"ARTIFACT {rel} none (no certificate)"
