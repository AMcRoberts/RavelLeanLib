import Implementation.Substitutions.SourceNeighborArtifacts

/-! Plain-text codec for `NeighborArtifact`: whitespace-separated tokens, rationals as `n/d`.
Stored witnesses are string literals, decoded at run time; elaborating tens of thousands of
rational literals as terms is far too slow, and nothing about the encoding is trusted anyway:
a decoded artifact is only ever used after `neighborCheck`. -/
namespace Implementation.Substitutions

private def ratTok (q : ℚ) : String := s!"{q.num}/{q.den}"

/-- Layout: `K n bnd(n*n) |a| a theta rho Rb Eb Plow B s |vertices| (coords(n) b b')* |u| u`. -/
def NeighborArtifact.toTokens (A : NeighborArtifact) : String :=
  let n := A.bnd.length
  let ratList := fun (l : List ℚ) => String.intercalate " " (l.map ratTok)
  String.intercalate " " <|
    [toString A.K, toString n] ++ A.bnd.map ratList ++
    [toString A.a.length, ratList A.a,
     ratTok A.theta, ratTok A.rho, ratTok A.Rb, ratTok A.Eb, ratTok A.Plow,
     toString A.B, ratTok A.s, toString A.vertices.length] ++
    A.vertices.map (fun v => ratList v.1 ++ s!" {v.2.1} {v.2.2}") ++
    [toString A.u.length, ratList A.u]

abbrev TokP := StateT (List String) Option

private def tokP : TokP String := fun
  | [] => none
  | t :: r => some (t, r)

private def natP : TokP ℕ := do
  match (← tokP).toNat? with
  | some n => pure n
  | none => failure

private def ratP : TokP ℚ := do
  match (← tokP).splitOn "/" with
  | [n, d] =>
    match n.toInt?, d.toNat? with
    | some n, some d => pure (mkRat n d)
    | _, _ => failure
  | _ => failure

private def listP {α : Type} (p : TokP α) : TokP (List α) := do
  let k ← natP
  (List.range k).mapM fun _ => p

def NeighborArtifact.ofTokens (str : String) : Option NeighborArtifact :=
  let toks := ((str.split Char.isWhitespace).toList.map (·.toString)).filter (· ≠ "")
  let parser : TokP NeighborArtifact := do
    let K ← natP
    let n ← natP
    let bnd ← (List.range n).mapM fun _ => (List.range n).mapM fun _ => ratP
    let a ← listP ratP
    let theta ← ratP
    let rho ← ratP
    let Rb ← ratP
    let Eb ← ratP
    let Plow ← ratP
    let B ← natP
    let s ← ratP
    let vertices ← listP (do
      let coords ← (List.range n).mapM fun _ => ratP
      let b ← natP
      let b' ← natP
      pure (coords, b, b'))
    let u ← listP ratP
    pure { K, bnd, a, theta, rho, Rb, Eb, Plow, B, s, vertices, u }
  (parser.run toks).map (·.1)

end Implementation.Substitutions
