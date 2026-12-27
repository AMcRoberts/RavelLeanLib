import Lean.Data.Json
import Foundations.Substitutions.Evolution.FaceTate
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

structure ScalarContact where
  left : Nat
  right : Nat
  offset : List Int
  deriving FromJson, ToJson

/-- Optional finite Scalar readout on the supplied directive and pulse cuts. -/
structure ScalarRequest where
  primes : List Nat := []
  contacts : List ScalarContact := []
  precision : Nat := 1
  axis : Nat := 0
  localPlaces : Bool := true
  continuation : List Nat := []
  targets : List Nat := []
  via : List Nat := []
  sheets : List Nat := [0]
  dag : Bool := true
  generators : List (List (List Int)) := []
  scale : Int := 1
  deriving FromJson, ToJson

private def named (labels : List String) (row : Json) : Except String Json := do
  let cells ← row.getArr?
  unless cells.size == labels.length do throw "invalid Scalar row"
  return Json.mkObj (labels.zip cells.toList)

private def table (labels : List String) (rows : Json) : Except String Json := do
  return .arr (← (← rows.getArr?).mapM (named labels))

open Foundations.Substitutions.Evolution.FaceTate

private def threadValues (classes : Array Json) (ps : List Nat) (k : Nat) (r : Json) :
    Except String (List (String × Json)) := do
  let #[_,_,_,_,idx,mat] ← r.getArr? | throw "invalid thread"
  let some cl := classes[← idx.getNat?]? | throw "invalid class"
  let q : List Int ← fromJson? (← cl.getObjVal? "normalized")
  let X : Array (Array Int) ← fromJson? mat
  let integral := q.map fun b => X.map fun line => line.map (coordinate b)
  let digits := ps.map fun p => q.map fun b => X.map fun line => line.map (digit p k b)
  let principalTwo := if X.size == 4 then
    ps.map fun p => q.map fun b => X.mapIdx fun i line =>
      line.mapIdx fun j x => principal p b x X[0]![0]! (i == j)
    else []
  let phases ← (← (← cl.getObjVal? "phases").getArr?).mapM fun layer => do
    let places ← (← layer.getArr?).mapM fun place => do
      let #[prime,prec,_,w] ← place.getArr? | throw "invalid phase"
      let coeff : List Int ← fromJson? w
      let p ← prime.getNat?
      let power ← prec.getNat?
      return toJson (coeff.map fun b => X.map fun line => line.map (digit p power b))
    return Json.arr places
  return [("integral",toJson integral),("digits",toJson digits),
    ("principalTwo",toJson principalTwo),("phaseDigits",.arr phases)]

private def scalarJson (raw : Json) : Except String Json := do
  let #[levels,aux,marks,ids,occ,pairData,gen,runs,contacts,joins,fieldIds,locals,realization] ← raw.getArr?
    | throw "invalid Scalar profile"
  let levels ← table ["det","adjugate","places"] levels
  let marks ← table ["offset","firstNonzero","residues","auxiliary"] marks
  let occ ← (← occ.getArr?).mapM (table ["index","prefix","left","right","before","after"])
  let pairData ← (← pairData.getArr?).mapM fun recd => do
    let #[pair,typed,first,splitAt,states] ← recd.getArr? | throw "invalid Scalar pair"
    let rows ← table ["frame","difference","moving","correction","accumulated","equal","relativePrefix"] states
    return Json.mkObj [("pair",pair),("hasKinds",typed),("firstEqual",first),
      ("firstDistinct",splitAt),("states",rows)]
  let runs ← (← runs.getArr?).mapM fun recd => do
    let #[sheet,runId,nodes,targets] ← recd.getArr? | throw "invalid Scalar run"
    let rows ← table ["cell","displacement","parents","count"] nodes
    let answers ← table ["cell","count","roots","via","productSum","letterSum",
      "orderedPairSum","representative","alternative","relative","diamonds","displacement",
      "differenceGcd","firstDistinctPower","differenceBasis","smith","imageExponents","rootProducts"] targets
    return Json.mkObj [("sheet",sheet),("run",runId),("nodes",rows),("targets",answers)]
  let contacts ← (← contacts.getArr?).mapM fun c => do
    let #[states,edges,mass,entered,live] ← c.getArr? | throw "invalid Scalar contact"
    let nodes ← table ["depth","left","right","offset","prefixDifference","count","width",
      "representative","relativeSum","constant","coincident"] states
    let arrows ← table ["source","target","leftIndex","rightIndex","leftCut","rightCut",
      "leftTransport","rightTransport","weight"] edges
    return Json.mkObj [("states",nodes),("edges",arrows),("initialWidth",mass),
      ("enteredFraction",entered),("survivors",live)]
  let joins ← table ["cell","distinctPaths","bySupport"] joins
  let locals ← table ["prime","ramification","degree","idealRows","moduli","values"] locals
  let #[axis,direction,primes,precision,markClass,classes,links,dimension] ← realization.getArr?
    | throw "invalid quotient data"
  let classes ← (← classes.getArr?).mapM fun cl => do
    let #[h,raw,arch,digits,phases,ceilings] ← cl.getArr? | throw "invalid quotient class"
    let z : Array Int ← fromJson? ceilings
    let total := z.foldl (· + ·) 0
    let height : Int ← fromJson? h
    let pivot ← axis.getNat?
    let q := z.mapIdx fun i x => balanced height total x (i == pivot)
    unless q == (← fromJson? raw) do throw "inconsistent quotient representative"
    return Json.mkObj [("indexSum",h),("normalized",toJson q),("stable",arch),
      ("digits",digits),("phases",phases)]
  let ps : List Nat ← fromJson? primes
  let k ← precision.getNat?
  let links ← (← links.getArr?).mapM fun recd => do
    let #[r,t,i,ix,cid,_] ← recd.getArr? | throw "invalid root link"
    let fields ← threadValues classes ps k recd
    return Json.mkObj ([("runIndex",r),("targetIndex",t),("rootIndex",i),("mark",ix),
      ("classId",cid)] ++ fields)
  let joint := Json.mkObj [("axis",axis),("perronRight",direction),("primes",primes),
    ("precision",precision),("markClass",markClass),("classes",.arr classes),
    ("rootThreads",.arr links),("dimension",dimension)]
  return Json.mkObj [("levels",levels),("auxiliaryModuli",aux),("marks",marks),
    ("pointMarkIds",ids),("occurrences",.arr occ),("pairs",.arr pairData),
    ("generators",gen),("contacts",.arr contacts),("joins",joins),("runs",.arr runs),("markFieldIds",fieldIds),("localPlaces",locals),("realization",joint)]

private def scalarInput {n : Nat} (sc : ScalarRequest) (req : Input) (P : Program n)
    (seeds : List (Seed n)) (kinds paths : Array (List Nat)) : Except String Json := do
  unless sc.axis < n do throw "invalid quotient axis"
  unless sc.precision > 0 && sc.primes.Nodup && sc.sheets.Nodup do
    throw "need positive precision and distinct primes and sheets"
  unless sc.continuation.all (· < req.rules.length) && sc.sheets.all (· < seeds.length) do
    throw "unknown continuation rule or sheet"
  let mut contacts := #[]
  for ⟨a,b,v⟩ in sc.contacts do
    unless a < n && b < n && v.length == n do throw "invalid contact"
    contacts := contacts.push (Json.arr #[toJson a,toJson b,toJson v])
  let mut sites := #[]
  let mut schedules := #[]
  if !sc.targets.isEmpty || !sc.via.isEmpty then
    let some pulse := req.pulse? | throw "Scalar targets require pulse"
    unless !sc.targets.isEmpty && !sc.sheets.isEmpty && !pulse.runs.isEmpty do
      throw "need at least one target, sheet and run"
    unless (sc.targets ++ sc.via).all (· < pulse.cells.length) do throw "unknown history cell"
    unless pulse.holds.all List.isEmpty do throw "held ticks have no Perron duration"
    let cells := pulse.cells.toArray.map (fun v => ports P (vector n v))
    sites := pulse.cells.toArray
    for s in sc.sheets do
      let some seed := seeds[s]? | throw "invalid history sheet"
      let sheet := initialPorts P seed cells
      for (done,r) in pulse.runs.zipIdx do
        let (dates,_,_) ← sweepWithOpenings cells sheet done none [] []
        schedules := schedules.push (.arr #[toJson s,toJson r,toJson dates])
  return .arr #[toJson sc.primes,toJson sc.precision,toJson sc.targets,toJson sc.via,
    toJson sc.dag.toNat,toJson sc.generators,toJson sites,.arr schedules,toJson kinds,
    toJson paths,toJson req.rules,toJson sc.continuation,toJson sc.scale,.arr contacts,toJson sc.localPlaces.toNat,toJson sc.axis]

structure TrackRequest where
  scalar? : Option ScalarRequest := none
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
  unless vals.size == names.length + 1 do throw "invalid place output"
  let baseFields := names.zip vals.toList
  let extra := vals.back!
  if (← extra.getArr?).isEmpty then return Json.mkObj baseFields
  return Json.mkObj (("scalar",← scalarJson extra)::baseFields)

def track {n : Nat} (cfg : TrackRequest) (req : Input) (rules seq : List (Rule n))
    (P : Program n) (seeds : List (Seed n)) : Except String Json := do
  if cfg.reference.isEmpty then throw "adelic.reference needs a nonempty sequence of rule indices"
  for i in cfg.reference do
    unless i < rules.length do throw "invalid reference index"
  let rev := (traceLevels (base n) seq).reverse
  let mut kinds : Array (List Nat) := #[]
  let mut paths : Array (List Nat) := #[]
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
      kinds := kinds.push (hist.map fun e => e.1.val)
      paths := paths.push hit.path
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
  let sc ← match cfg.scalar? with
    | none => pure (Json.arr #[])
    | some s => scalarInput s req P seeds kinds paths
  let measure := fun (ref : List Nat) => profile (Json.arr #[toJson mats,toJson req.actions,
    toJson ref,.arr points,toJson cfg.pairs,toJson (cfg.windows?.getD []),sc])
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
    | .ok x => do
      let x ← match x.getObjVal? "scalar" with
        | .ok opts => do
          let _ ← opts.getObj?
          pure (x.setObjVal! "scalar" ((toJson ({} : ScalarRequest)).mergeObj opts))
        | .error _ => pure x
      pure (some (← fromJson? x))
    | .error _ => pure none
  run (← fromJson? data) cfg

end FaceCLI

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: face-oracle INPUT.json"; return 2
  match FaceCLI.process (← IO.FS.readFile path) with
  | .error e => IO.eprintln e; return 1
  | .ok answer => IO.println answer.compress; return 0
