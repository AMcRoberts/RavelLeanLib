import Lean.Data.Json
import Foundations.Substitutions.Evolution.FacePulse
import Foundations.Substitutions.Evolution.FaceTrace

open Lean Foundations.Substitutions.Evolution.FaceOracle

namespace FaceCLI

structure RawSeed where
  K : List Int
  cells : List (List Int)
  deriving FromJson

structure Query where
  u : List Int
  kind : Nat
  deriving FromJson

structure PulseRequest where
  cells : List (List Int)
  runs : List (List Nat)
  holds : List (List Nat)
  openings? : Option (List (Nat × Nat)) := none
  watch? : Option (List (Nat × Nat)) := none
  deriving FromJson

structure Input where
  pulse? : Option PulseRequest := none
  rules : List (List (List Nat))
  actions : List Nat
  ideals : List RawSeed
  queries : List Query
  deriving FromJson

def index (n i : Nat) : Except String (Fin n) :=
  if h : i < n then .ok ⟨i,h⟩ else .error s!"invalid axis {i} for dimension {n}"

def rule (n : Nat) (r : List (List Nat)) : Except String (Rule n) := do
  unless r.length == n && r.all (fun w => !w.isEmpty) do
    throw "every rule must have one nonempty word per axis"
  let ws ← r.mapM (fun w => w.mapM (index n))
  return fun j => ws[j.val]?.getD []

def seed (n : Nat) (raw : RawSeed) : Except String (Seed n) := do
  unless raw.K.length == n && raw.K.all (fun v => 0 < v) do throw "invalid box"
  let I : Seed n := ⟨vector n raw.K,raw.cells⟩
  unless raw.cells.all (fun xs => xs.length == n && (List.finRange n).all (fun a =>
    let v := vector n xs a
    0 ≤ v && v < I.box a)) do throw "cell outside the box"
  unless I.closed do throw "seed is not a downset"
  return I

def hitJson {n : Nat} : Option (Hit n) → Json
  | none => .null
  | some h => Json.mkObj [("origin",toJson (coordList h.origin)),
      ("kind",toJson h.kind.val),("path",toJson h.path)]

def query {n : Nat} (P : Program n) (seeds : List (Seed n)) (q : Query) :
    Except String Json := do
  unless q.u.length == n do throw "wrong numerator dimension"
  let j ← index n q.kind
  let x := (cache (vector n q.u)).get
  let hits := seeds.map fun I => observe P I x j
  let mask := hits.foldr (fun h a => 2*a + (if h.isSome then 1 else 0)) 0
  return Json.mkObj [("mask",toJson mask),("age",toJson (age hits)),
    ("hits",.arr (hits.map hitJson).toArray)]

@[extern "face_places"] opaque placeEval (data : @& String) : String

structure TrackRequest where
  reference : List Nat
  pairs : List (List Nat)
  offsets? : Option (List (List Int)) := none
  windows? : Option (List (List Nat)) := none
  extraReferences? : Option (List (List Nat)) := none
  deriving FromJson

def profile (data : Json) : Except String Json := do
  let payload := String.intercalate "," ((← data.getArr?).toList.map Json.compress)
  let raw := placeEval payload
  let .ok result := Json.parse raw | throw s!"adelic evaluation failed: {raw.take 240}"
  let vals ← result.getArr?
  let names := ["polynomial","perron","embeddings","radius","integralBasis","lengths",
                "beta","primes","values","samples","motionHeight","motionOrder","windowSamples","windowHeight","windowOrder"]
  unless vals.size == names.length do throw "invalid place output"
  return Json.mkObj (names.zip vals.toList)

def track {n : Nat} (cfg : TrackRequest) (req : Input) (rules seq : List (Rule n))
    (P : Program n) (seeds : List (Seed n)) : Except String Json := do
  if cfg.reference.isEmpty then throw "adelic.reference needs a nonempty sequence of rule indices"
  for i in cfg.reference do
    unless i < rules.length do throw "invalid reference index"
  let rev := (traceLevels (base n) seq).reverse
  let mut traces : Array (List (Vec n)) := #[]
  let mut descriptors : Array Json := #[]
  for (q,qi) in req.queries.zipIdx do
    let j ← index n q.kind
    let u := vector n q.u
    for (seed,si) in seeds.zipIdx do
      let some hit := observe P seed u j | continue
      let some path := backwards (j,u) rev hit.path | throw "invalid occurrence history"
      let hist := path.reverse
      let some (a,v) := hist.head? | throw "empty history"
      unless a == hit.kind && coordList v == coordList hit.origin do
        throw "occurrence history does not reach its seed"
      traces := traces.push (hist.map Prod.snd)
      descriptors := descriptors.push (Json.mkObj [("query",toJson qi),("sheet",toJson si),
        ("kinds",toJson (hist.map fun e => e.1.val))])
  for v in cfg.offsets?.getD [] do
    unless v.length == n do throw "invalid probe offset"
    traces := traces.push (List.replicate (seq.length+1) (vector n v))
    descriptors := descriptors.push (Json.mkObj [("offset",toJson v)])
  let count := traces.size
  for pair in cfg.pairs do
    let [i,j] := pair | throw "each pair needs two hit indices"
    unless i < count && j < count do throw "invalid hit index in adelic.pairs"
    traces := traces.push ((traces[i]!.zip traces[j]!).map (fun e => minus e.1 e.2))
    descriptors := descriptors.push (Json.mkObj [("difference",toJson pair)])
  for w in (cfg.windows?.getD []) do
    let [i,a,b] := w | throw "window needs track index, first and last frame"
    unless i < traces.size && a < b && b ≤ seq.length do throw "invalid observation window"
  let mut points : Array Json := #[]
  for path in traces do
    let mut last := path.head!
    for (v,t) in path.zipIdx do
      points := points.push (Json.arr #[toJson t,toJson (coordList v),toJson (coordList last)])
      last := v
  let axes := List.finRange n
  let mats := rules.map fun s => axes.map fun a => axes.map fun b => (s b).count a
  let measure := fun (ref : List Nat) => profile (Json.arr #[toJson mats,toJson req.actions,
    toJson ref,.arr points,toJson cfg.pairs,toJson (cfg.windows?.getD [])])
  let res ← measure cfg.reference
  let mut extras : Array Json := #[]
  for ref in (cfg.extraReferences?.getD []) do
    if ref.isEmpty || ref.any (· ≥ rules.length) then throw "invalid additional reference"
    extras := extras.push (Json.mkObj [("reference",toJson ref),("field",← measure ref)])
  return Json.mkObj [("reference",toJson cfg.reference),("matrices",toJson mats),
    ("tracks",.arr descriptors),("points",.arr points),("field",res),("windows",toJson (cfg.windows?.getD [])),("extraReferences",.arr extras)]

def run (req : Input) (cfg : Option TrackRequest) : Except String Json := do
  let first :: _ := req.rules | throw "no rules"
  let n := first.length
  if n == 0 || req.ideals.isEmpty then throw "empty alphabet or no sheets"
  let rules ← req.rules.mapM (rule n)
  let start :: _ := rules | throw "no rules"
  let axes := List.finRange n
  for a in axes do
    unless axes.any (fun j => (start j).contains a) do throw "zero incidence row"
  for s in rules do
    for j in axes do
      for a in axes do
        unless cfg.isSome || (s j).count a == (start j).count a do throw "different incidence matrices"
  let seq ← req.actions.mapM fun a =>
    match rules[a]? with
    | some s => Except.ok s
    | none => Except.error s!"unknown action {a}"
  let seeds ← req.ideals.mapM (seed n)
  let P := compile n seq
  let rows ← req.queries.mapM (query P seeds)
  let mut original := [("frame",toJson seq.length),("records",.arr rows.toArray)]
  if let some pulse := req.pulse? then
    unless (pulse.runs.length == pulse.holds.length) && pulse.cells.all (fun v => v.length == n)
      && pulse.cells.Nodup do throw "invalid pulse cells or schedules"
    let cells := pulse.cells.toArray.map (fun v => ports P (vector n v))
    let some firstSeed := seeds.head? | throw "pulse requires seed"
    let sheet := initialPorts P firstSeed cells
    let dates ← (pulse.runs.zip pulse.holds).mapM fun (done,hold) => do
      if hold.length > 1 then throw "at most one held site per run"
      sweepWithOpenings cells sheet done hold.head? (pulse.watch?.getD []) (pulse.openings?.getD [])
    original := ("pulseDates",toJson (dates.map Prod.fst))::original
    if pulse.watch?.isSome then
      original := ("pulseSnapshot",toJson (dates.map (fun t => t.2.1)))::original
    if pulse.openings?.isSome then
      original := ("pulseOpenings",toJson (dates.map (fun t => t.2.2)))::original
  match cfg with
  | none => return Json.mkObj original
  | some t => return Json.mkObj (("adelic",← track t req rules seq P seeds)::original)

def process (input : String) : Except String Json := do
  let data ← Json.parse input
  let cfg ← match data.getObjVal? "adelic" with
    | .ok x => do pure (some (← fromJson? x))
    | .error _ => pure none
  run (← fromJson? data) cfg

end FaceCLI

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: face-oracle INPUT.json"; return 2
  match FaceCLI.process (← IO.FS.readFile path) with
  | .error e => IO.eprintln e; return 1
  | .ok answer => IO.println answer.compress; return 0
