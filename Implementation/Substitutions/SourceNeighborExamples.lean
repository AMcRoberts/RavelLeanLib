import Implementation.Substitutions.SourceNeighborCertificate

/-! Exact staged neighbor search. A bounded search failure is inconclusive, not a
mathematical failure. Acceptance is certified by `neighborCheck_sound`; this runner
does not establish termination of the search for every irreducible Pisot input. -/

namespace Implementation.Substitutions
open Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

/-- Cheap exact linear queries for the proposal only. The checked principal-root
bracket and rational polynomial evaluations avoid repeating root bisection.
Higher-degree queries use the existing certified oracle. No correctness premise
about this proposer is used: the final checker uses `pO`, and rejection falls back. -/
def proposalOracle (p : ParrySourceParam) : SignOracle p.rel :=
  let original := pO p
  let polynomial := Foundations.RootIsolation.quotientRelationPolynomial p.rel
  let lo := p.certificate.slab.lower
  let hi := p.certificate.slab.upper
  -- 2^-80 rational bracket of beta by exact bisection of the defining polynomial, computed once.
  let sLo := Foundations.RootIsolation.rationalSign (polynomial.eval lo)
  let bracket := (List.range 80).foldl (fun (b : ℚ × ℚ) _ =>
    let mid := (b.1 + b.2) / 2
    if Foundations.RootIsolation.rationalSign (polynomial.eval mid) == sLo then (mid, b.2) else (b.1, mid))
    (lo, hi)
  let approx := (bracket.1 + bracket.2) / 2
  let slack : ℚ := (bracket.2 - bracket.1) *
    (1 + ((List.range p.rel.length).map fun (i : ℕ) => (((i : ℚ) + 1) * (1 + |approx|) ^ i)).sum)
  { sign := fun v =>
      let coefficients := (List.finRange p.rel.length).map v
      if (coefficients.drop 2).all (· == 0) then
        let a := coefficients.getD 0 0
        let b := coefficients.getD 1 0
        let sb := Foundations.RootIsolation.rationalSign (b : ℚ)
        if b = 0 then Foundations.RootIsolation.rationalSign (a : ℚ)
        else
          let t := -(a : ℚ)/(b : ℚ)
          if t ≤ lo then sb
          else if hi ≤ t then -sb
          else -sb * Foundations.RootIsolation.rationalSign (polynomial.eval t)
      else
        -- Horner at the approximation; a clear margin decides the sign, otherwise the certified
        -- oracle.  Proposal only: acceptance is always re-checked with `pO`.
        let value := (List.range p.rel.length).foldr
          (fun i acc => acc * approx + ((coefficients.getD i 0 : ℤ) : ℚ)) 0
        let scale := ((coefficients.map fun c => |((c : ℤ) : ℚ)|).foldl max 0) * slack
        if scale < |value| then Foundations.RootIsolation.rationalSign value
        else original.sign v }

/-- Refine between a checked passing lower bound and a failing upper bound. -/
def refineLower (test : ℚ → Bool) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    let mid := (lo+hi)/2
    if test mid then refineLower test fuel mid hi else refineLower test fuel lo mid

/-- Find a positive derivative lower bound, then tighten it instead of stopping at 1.
The ordinary certificate checker still verifies the proposed bound. -/
def derivativeLower (p : ParrySourceParam) (fuel : ℕ) (fast : Bool := true) : Option ℚ :=
  let O := if fast then proposalOracle p else pO p
  let derivative := materializeQV (derivq p.rel)
  let test := fun c => nonnegTest O (derivative - c • qone p.rel)
  ((List.range fuel).map fun k => (1 : ℚ) / 2^k).find? test |>.map fun lo =>
    match findUp (fun c => !test c) lo fuel with
    | none => lo
    | some hi => refineLower test 12 lo hi

/-- First index satisfying a monotone test, or the exclusive end. This is only
a search proposal; no monotonicity fact is assumed by the final checker. -/
def stripLowerBound (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then stripLowerBound test fuel lo mid
      else stripLowerBound test fuel (mid+1) hi
    else lo

/-- Search the exact Perron strip first. For each tail and label pair, two
exact sign searches restrict the constant coordinate. If this proposal misses
anything, `neighborCheck` rejects it and the full-box fallback runs. -/
def stripStartVerts (p : ParrySourceParam) (ρ : ℚ) (B : ℕ) : List (NVert p.rel p.scan.N) :=
  let O := proposalOracle p
  let weights := cachedWeightData p
  let W := fun b => (weights.down b).down
  let count := 2*B+1
  (intBox (p.rel.length-1) B).flatMap fun tail =>
    let vector := fun k => materializeQV (listToQV p.rel (((k : ℤ)-B)::tail))
    (List.finRange p.scan.N).flatMap fun b => (List.finRange p.scan.N).flatMap fun b' =>
      let lower := stripLowerBound (fun k => posTest O (W b + vector k)) count 0 count
      let upper := stripLowerBound (fun k => !posTest O (W b' - vector k)) count 0 count
      (List.range (upper-lower)).filterMap fun offset =>
        let d := vector (lower+offset)
        if d = 0 ∧ b = b' then none
        else if posTest O (W b+d) && posTest O (W b'-d) && !emptyTest O ρ d then
          some (d,b,b')
        else none

def vertexCoordinates {rel : List ℤ} {N : ℕ} (Z : List (NVert rel N)) :
    List (List ℚ × ℕ × ℕ) :=
  Z.map fun v => ((List.finRange rel.length).map v.1, v.2.1.val, v.2.2.val)

/-- First index of each vertex, by hash; absent vertices map to `Z.length`.  Search-only
replacement for `Z.idxOf` (not kernel-reducible: used only by the `Fast` run paths). -/
def vertIndexMap {rel : List ℤ} {N : ℕ} (Z : List (NVert rel N)) : Std.HashMap (List ℤ) ℕ :=
  (Z.foldl (fun (acc : Std.HashMap (List ℤ) ℕ × ℕ) v =>
    (acc.1.insertIfNew (vertKey v) acc.2, acc.2 + 1)) ({}, 0)).1

def vertIdx {rel : List ℤ} {N : ℕ} (Z : List (NVert rel N)) (m : Std.HashMap (List ℤ) ℕ)
    (t : NVert rel N) : ℕ := m.getD (vertKey (matVert t)) Z.length

/-- Propose weights using cached target indices. Multiplicities are retained.
This is only a proposal: the unchanged executable checker must certify it. -/
def cachedDriftWeights {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N))
    (s : ℚ) (steps : ℕ) : List ℚ :=
  let rows := Z.map fun v => (nTargets edges v).map (Z.idxOf ·)
  let seed := (Z.map fun _ => (1 : ℚ)).toArray
  let result := (List.range steps).foldl (fun u _ =>
    (rows.map fun row => 1 + (row.map fun i => u[i]?.getD 0).sum / s).toArray) seed
  result.toList

/-- Exact rational resolvent proposal `(s I - M) u = 1`. The final drift
checker, not the solver, certifies positivity and the inequality. -/
def denseDriftWeights {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) : Option (List ℚ) := do
  let rows := (Z.map fun v => (nTargets edges v).map (Z.idxOf ·)).toArray
  let mat := (Array.range Z.length).map fun i => (Array.range (Z.length+1)).map fun j =>
    if j = Z.length then 1 else
      (if i = j then s else 0) - ((rows[i]!.count j : ℕ) : ℚ)
  let u ← Foundations.Substitutions.CertificateGenerator.solveAug Z.length mat
  return u.toList

/-- Reachability on the computed sparse graph; integer indices retain edge multiplicity. -/
def neighborReachable (rows : Array (List ℕ)) (start : ℕ) : List ℕ :=
  (List.range rows.size).foldl (fun seen _ =>
    (seen ++ seen.flatMap (fun i => rows[i]?.getD [])).eraseDups) [start]

def neighborRows {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) : Array (List ℕ) :=
  (Z.map fun v => ((nTargets edges v).map (Z.idxOf ·)).filter (· < Z.length)).toArray

def neighborComponents (rows : Array (List ℕ)) : List (List ℕ) := Id.run do
  let n := rows.size
  let reach := (List.range n).map (neighborReachable rows) |>.toArray
  let mut remaining := List.range n
  let mut blocks : List (List ℕ) := []
  for i in List.range n do
    if remaining.contains i then
      let block := remaining.filter fun j => (reach[i]!).contains j && (reach[j]!).contains i
      blocks := blocks ++ [block]
      remaining := remaining.filter fun j => !block.contains j
  return blocks

/-- Solve sink strongly connected blocks first, propagating solved contributions.
This is an untrusted proposal; `driftOK` checks its answer independently. -/
def componentDriftWeights {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) : Option (List ℚ) := Id.run do
  let n := Z.length
  let rows := neighborRows edges Z
  let mut blocks := neighborComponents rows
  let mut weights : Array (Option ℚ) := Array.replicate n none
  for _ in List.range blocks.length do
    let ready := blocks.find? fun block => block.all fun i => (rows[i]!).all fun j =>
      block.contains j || (weights[j]!).isSome
    match ready with
    | none => return none
    | some block =>
      let a := block.toArray
      let matrix := (Array.range a.size).map fun r => (Array.range (a.size+1)).map fun c =>
        if c = a.size then
          1 + ((rows[a[r]!]!).filterMap fun j =>
            if block.contains j then none else weights[j]!).sum
        else (if r = c then s else 0) - ((rows[a[r]!]!).count a[c]! : ℚ)
      match Foundations.Substitutions.CertificateGenerator.solveAug a.size matrix with
      | none => return none
      | some u =>
        for r in Array.range a.size do
          weights := weights.set! a[r]! (some u[r]!)
        blocks := blocks.filter (· != block)
  return weights.toList.mapM id

def rationalDriftWeights {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) : Option (List ℚ) :=
  match componentDriftWeights edges Z s with
  | some u => if driftOK edges Z u s then some u else denseDriftWeights edges Z s
  | none => denseDriftWeights edges Z s

def proposeDriftWeights {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) (steps : ℕ) : List ℚ :=
  let u := cachedDriftWeights edges Z s steps
  if driftOK edges Z u s then u else (rationalDriftWeights edges Z s).getD u

/-- Hash-indexed variant of `cachedDriftWeights` for the interpreted run paths. -/
def cachedDriftWeightsFast {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N))
    (s : ℚ) (steps : ℕ) : List ℚ :=
  let index := vertIndexMap Z
  let rows := Z.map fun v => (nTargets edges v).map (vertIdx Z index)
  let seed := (Z.map fun _ => (1 : ℚ)).toArray
  ((List.range steps).foldl (fun u _ =>
    (rows.map fun row => 1 + (row.map fun i => u[i]?.getD 0).sum / s).toArray) seed).toList

def proposeDriftWeightsFast {rel : List ℤ} {N : ℕ}
    (edges : List (NEdge rel N)) (Z : List (NVert rel N)) (s : ℚ) (steps : ℕ) : List ℚ :=
  let u := cachedDriftWeightsFast edges Z s steps
  if driftOK edges Z u s then u else (rationalDriftWeights edges Z s).getD u

/-- Compute the geometry once, independently of graph and weight construction. -/
def neighborBounds (p : ParrySourceParam) (stripFirst : Bool := true) : Option (NeighborData p) := do
  let O := if stripFirst then proposalOracle p else pO p
  let edges := edgesOf p
  let (K,bnd,θ) ← chooseContraction O 40
  let a := (List.range K).map (digitBound O edges)
  let ρ := a.sum / (1-θ)
  let Rb := (searchUp (fun r => (List.finRange p.rel.length).all fun i =>
    absLeOne O (rq p.rel i) r) (1/64) 60 12).getD 0
  let Eb := (searchUp (fun r => (List.finRange p.scan.N).all fun b =>
    absLeOne O (wvec p b) r) (1/64) 60 12).getD 0
  let Plow ← derivativeLower p 60 stripFirst
  let B := ⌈2*ρ+Eb*Rb/Plow⌉₊
  let s := p.certificate.slab.lower
  return ⟨K,bnd,a,θ,ρ,Rb,Eb,Plow,B,s,[],[]⟩

/-- Executable candidate construction; only the final check certifies its output. -/
def neighborCandidateAttempt (p : ParrySourceParam) (graphFuel driftSteps : ℕ)
    (stripFirst : Bool) : Option (NeighborData p) := do
  let base ← neighborBounds p stripFirst
  let O := if stripFirst then proposalOracle p else pO p
  let edges := edgesOf p
  let ρ := base.ρ
  let B := base.B
  let s := base.s
  let finish := fun starts => do
    let Z ← if closureOKWithExtraEmpty edges O ρ localizedFractionOutside starts then
      some starts
      else nbfsWithExtraEmpty edges O ρ localizedFractionOutside graphFuel starts starts
    let u := proposeDriftWeights edges Z s driftSteps
    return { base with Z := Z, u := u }
  finish (if stripFirst then stripStartVerts p ρ B else licensedStartVerts p ρ B)

/-- Construct and check the cheap proposal first, with the original full-box
and certified-oracle path as fallback. Saved row answers are never selected. -/
def neighborCandidate (p : ParrySourceParam) (graphFuel driftSteps : ℕ)
    (stripFirst : Bool := true) : Option (NeighborData p) :=
  if !stripFirst then neighborCandidateAttempt p graphFuel driftSteps false
  else match neighborCandidateAttempt p graphFuel driftSteps true with
    | some D =>
      if neighborCheck p D then some D
      else neighborCandidateAttempt p graphFuel driftSteps false
    | none => neighborCandidateAttempt p graphFuel driftSteps false

/-- Prove public acceptance from the computed attempt once, without asking the
kernel to unfold both the selection check and its identical subsequent check. -/
theorem neighborCandidate_accepted_of_attempt (p : ParrySourceParam) (graphFuel driftSteps : ℕ)
    (h : (neighborCandidateAttempt p graphFuel driftSteps true).map (neighborCheck p) = some true) :
    (neighborCandidate p graphFuel driftSteps).map (neighborCheck p) = some true := by
  cases ha : neighborCandidateAttempt p graphFuel driftSteps true with
  | none => simp [ha] at h
  | some D =>
    have hc : neighborCheck p D = true := by simpa [ha] using h
    simp [neighborCandidate, ha, hc]

def progressLine (message : String) : IO Unit := do
  IO.println message
  (← IO.getStdout).flush

/-- Print each completed exact stage before beginning the next expensive stage. -/
def neighborSearchStages (rel : List ℤ) (graphFuel : ℕ := 400)
    (driftFuel : ℕ := 60) (throughStage : ℕ := 4) : IO Unit := do
  let began ← IO.monoMsNow
  match hi : constructBetaInverse ⟨rel.length, rel.map Neg.neg⟩ with
  | .error _ => IO.println "inverse unavailable"
  | .ok inv =>
    match hc : classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => IO.println "outside the irreducible-Pisot law"
    | .budgetExhausted n => IO.println s!"certificate budget exhausted: {n}; inconclusive"
    | .certified C hC =>
      let p := ParrySourceParam.ofCertified rel inv hi C hC
      IO.println s!"rel={rel}; digits={p.scan.digits}; N={p.scan.N}; wrap={p.scan.wrap}"
      progressLine s!"elapsed admission: {(← IO.monoMsNow)-began} ms"
      let O := proposalOracle p
      let edges := edgesOf p
      progressLine s!"elapsed edge table: {(← IO.monoMsNow)-began} ms"
      let mut contraction := none
      for k in List.range 40 do
        let matrix := bndMatrixData O (k+1)
        let bnd := matrixDataFn matrix
        let theta := ((List.finRange rel.length).map fun i =>
          ((List.finRange rel.length).map fun j => bnd i j).sum).foldl max 0
        progressLine s!"power {k+1}: theta={theta}; elapsed={(← IO.monoMsNow)-began} ms"
        if theta ≤ 1/2 then
          contraction := some (k+1,bnd,theta)
          break
      let some (K,bnd,θ) := contraction | IO.println "K search budget exhausted; inconclusive"
      progressLine s!"elapsed contraction search: {(← IO.monoMsNow)-began} ms"
      let a := (List.range K).map (digitBound O edges)
      let ρ := a.sum / (1-θ)
      IO.println s!"contraction: K={K}; theta={θ}; digits={a}; rho={ρ}"
      progressLine s!"elapsed digit bounds: {(← IO.monoMsNow)-began} ms"
      let Rb := (searchUp (fun r => (List.finRange rel.length).all fun i =>
        absLeOne O (rq rel i) r) (1/64) 60 12).getD 0
      let Eb := (searchUp (fun r => (List.finRange p.scan.N).all fun b =>
        absLeOne O (wvec p b) r) (1/64) 60 12).getD 0
      let some Plow := derivativeLower p 60 |
        IO.println "derivative search budget exhausted; inconclusive"
      let B := ⌈2*ρ+Eb*Rb/Plow⌉₊
      IO.println s!"box: Rb={Rb}; Eb={Eb}; Plow={Plow}; B={B}"
      progressLine s!"elapsed bounds: {(← IO.monoMsNow)-began} ms"
      if throughStage ≤ 1 then return
      let starts := stripStartVerts p ρ B
      IO.println s!"starts: {starts.length}"
      progressLine s!"elapsed strip: {(← IO.monoMsNow)-began} ms"
      IO.println s!"licensed starts={vertexCoordinates starts}"
      if throughStage ≤ 2 then return
      let some Z := nbfsFast edges O ρ localizedFractionOutside graphFuel starts |
        IO.println "graph budget exhausted; inconclusive"
        if throughStage ≥ 4 then
          IO.println "trying the full-box fallback"
          let result := neighborCandidate p graphFuel driftFuel false
          IO.println s!"fallback accepted={result.map (neighborCheck p)}"
        return
      IO.println s!"closed graph: {Z.length} vertices"
      progressLine s!"elapsed graph: {(← IO.monoMsNow)-began} ms"
      IO.println s!"vertices={vertexCoordinates Z}"
      let diagonal := Z.filter fun v => decide (v.1 = 0 ∧ v.2.1 = v.2.2)
      IO.println s!"zero-diagonal labels: {diagonal.map fun v => v.2.1.val}"
      if throughStage ≤ 3 then return
      -- The checked bracket's lower endpoint is below beta, not an increasing-test search.
      let s := C.slab.lower
      let u := proposeDriftWeightsFast edges Z s driftFuel
      unless driftOK edges Z u s do
        IO.println s!"drift budget exhausted at s={s}; inconclusive"
        IO.println "trying the full-box fallback"
        let result := neighborCandidate p graphFuel driftFuel false
        IO.println s!"fallback accepted={result.map (neighborCheck p)}"
        return
      progressLine s!"elapsed weights: {(← IO.monoMsNow)-began} ms"
      let D : NeighborData p := ⟨K,bnd,a,θ,ρ,Rb,Eb,Plow,B,s,Z,u⟩
      let accepted := neighborCheck p D
      if accepted then
        IO.println s!"checks: all passed through neighborCheck; s={s}"
      else
        IO.println s!"checks: contraction={chkContraction p K bnd θ}; digits={chkDigits p K a}; box={chkBox p D}; start={chkStart p D}; graph={chkGraph p D}; s={s}"
      IO.println s!"weights={u}; accepted={accepted}"
      progressLine s!"elapsed verification: {(← IO.monoMsNow)-began} ms"
      unless accepted do
        IO.println "strip proposal rejected; trying the full-box fallback"
        let result := neighborCandidate p graphFuel driftFuel false
        IO.println s!"fallback accepted={result.map (neighborCheck p)}"

end Implementation.Substitutions

