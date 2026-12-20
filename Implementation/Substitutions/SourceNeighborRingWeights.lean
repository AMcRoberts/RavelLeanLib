import Implementation.Substitutions.SourceNeighborExamples

/-!
Exact witnesses in the relation's power basis. Solve `(beta I - M) u = 1`
using the companion action and the existing rational linear solver, block by
block. No finite-place input and no floating-point arithmetic occurs here.
The residual is checked coefficientwise. Small dyadic rational weights are
then proposed and checked by the existing independent rational drift checker.
-/
namespace Implementation.Substitutions
open Foundations.Substitutions Foundations.RootIsolation
open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

abbrev BasisWeight := Array ℚ

def basisWeightVector {rel : List ℤ} (w : BasisWeight) : QV rel := fun i => w[i.val]?.getD 0

/-- The field element is represented by coefficients of `1,beta,...`, not by
an evaluated decimal or an enormous rational obtained by substituting a rate. -/
def ringResolventWeights (rel : List ℤ) (rows : Array (List ℕ))
    (maxBlockDimension : ℕ := 256) : Option (Array BasisWeight) := Id.run do
  if hn : 0 < rel.length then
    let n := rel.length
    let C := greedyBoundMatrix rel
    let coord := fun k => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)
    let mut blocks := neighborComponents rows
    let mut weights : Array (Option BasisWeight) := Array.replicate rows.size none
    for _ in List.range blocks.length do
      let ready := blocks.find? fun block => block.all fun i => (rows[i]!).all fun j =>
        block.contains j || (weights[j]!).isSome
      match ready with
      | none => return none
      | some block =>
        let ids := block.toArray
        let dim := ids.size * n
        if maxBlockDimension < dim then return none
        let matrix := (Array.range dim).map fun r => (Array.range (dim+1)).map fun c =>
          let vertex := ids[r / n]!
          let axis := r % n
          if c = dim then
            (if axis = 0 then 1 else 0) +
              ((rows[vertex]!).filterMap fun j =>
                if block.contains j then none else
                  (weights[j]!).map fun w => w[axis]?.getD 0).sum
          else
            (if r / n = c / n then C (coord r) (coord c) else 0) -
              (if axis = c % n then ((rows[vertex]!).count ids[c / n]! : ℚ) else 0)
        match Foundations.Substitutions.CertificateGenerator.solveAug dim matrix with
        | none => return none
        | some solution =>
          for i in Array.range ids.size do
            weights := weights.set! ids[i]! (some ((Array.range n).map fun j => solution[i*n+j]!))
          blocks := blocks.filter (· != block)
    return weights.toList.mapM id |>.map List.toArray
  else return none

def ringResolventResidual (rel : List ℤ) (rows : Array (List ℕ))
    (weights : Array BasisWeight) : Array BasisWeight :=
  (Array.range rows.size).map fun i =>
    let left := betaPowerBox rel 1 (basisWeightVector (weights[i]?.getD #[]))
    (Array.range rel.length).map fun j =>
      let rhs := (if j = 0 then 1 else 0) +
        ((rows[i]?.getD []).map fun k => ((weights[k]?.getD #[])[j]?.getD 0)).sum
      if hj : j < rel.length then left.down ⟨j,hj⟩ - rhs else -rhs

def ringResolventCheck (rel : List ℤ) (rows : Array (List ℕ))
    (weights : Array BasisWeight) : Bool :=
  weights.size == rows.size && weights.all (fun w => w.size == rel.length) &&
    (ringResolventResidual rel rows weights).all (fun w => w.all (· == 0))

/-- One denominator and integer coordinates, in the ring's ordered power basis. -/
def basisWeightCoefficients (w : BasisWeight) : ℕ × List ℤ :=
  let den := w.foldl (fun d q => Nat.lcm d q.den) 1
  (den, w.toList.map fun q => q.num * (den / q.den : ℕ))

/-- Construct small dyadic proposals; the original exact checker is authority. -/
def roundedRingWeights (p : ParrySourceParam) (edges : List (NEdge p.rel p.scan.N))
    (Z : List (NVert p.rel p.scan.N)) (basis : Array BasisWeight)
    (levels : ℕ := 24) : Option (ℚ × List ℚ × ℕ) :=
  let polynomial := quotientRelationPolynomial p.rel
  (List.range levels).findSome? fun k =>
    let precision := k+1
    let bracket := refine polynomial precision
      { lower := p.certificate.slab.lower, upper := p.certificate.slab.upper }
    let scale : ℚ := 2^precision
    let rate := bracket.lower - 1/scale
    let midpoint := (bracket.lower+bracket.upper)/2
    let u := basis.toList.map fun w =>
      let value := (PolyQ.mk w.toList).eval midpoint
      (⌊value*scale⌋ : ℚ)/scale
    if posTest (pO p) (mulβ p.rel (qone p.rel) - rate • qone p.rel) &&
        driftOK edges Z u rate then some (rate,u,precision) else none

end Implementation.Substitutions
