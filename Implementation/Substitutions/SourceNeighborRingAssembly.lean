import Implementation.Substitutions.SourceHierarchyAssembly
import Implementation.Substitutions.SourceNeighborRingWeights

namespace Implementation.Substitutions
open Foundations.Substitutions Foundations.RootIsolation Foundations.Spectral
open Foundations.FiniteAdelicCarrier.Executable

open Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

def neighborRingSweepRow (rel : List ℤ) (maxTails maxVertices maxCheckVectors : ℕ) : IO Unit := do
  let started ← IO.monoMsNow
  progressLine s!"=== rel={rel}; basis=1,beta,...; polynomial={(quotientRelationPolynomial rel).coeffs} ==="
  match hi : constructBetaInverse ⟨rel.length,rel.map Neg.neg⟩ with
  | .error _ => progressLine "status=beta-inverse obstruction"
  | .ok inv =>
    match classifyRelationFromInverse rel inv 24 with
    | .lawFails _ => progressLine "status=beta-inverse obstruction"
    | .budgetExhausted n => progressLine s!"status=inconclusive; certificate candidates={n}"
    | .certified C hc =>
      let p := ParrySourceParam.ofCertified rel inv hi C hc
      progressLine s!"law=certified; digits={p.scan.digits}; N={p.scan.N}; wrap={p.scan.wrap}; rootBracket={(C.slab.lower,C.slab.upper)}"
      progressLine (hierarchyAssemblyReport p 1)
      let some base := neighborBounds p |
        progressLine "status=inconclusive; geometry proposal budget"
      let tailCount := (2*base.B+1)^(rel.length-1)
      progressLine s!"bounds: K={base.K}; theta={base.θ}; radius={base.ρ}; B={base.B}; tails={tailCount}"
      if maxTails < tailCount then
        progressLine "status=inconclusive; tail-enumeration resource limit"
        return
      let O := proposalOracle p
      let edges := edgesOf p
      let starts := stripStartVerts p base.ρ base.B
      progressLine s!"startCount={starts.length}"
      if maxVertices < starts.length then
        progressLine "status=inconclusive; graph resource limit"
        return
      let some Z := (if closureOKWithExtraEmpty edges O base.ρ localizedFractionOutside starts then
          some starts else nbfsWithExtraEmpty edges O base.ρ localizedFractionOutside 20000 starts starts) |
        progressLine "status=inconclusive; graph queue budget"
      if maxVertices < Z.length then
        progressLine "status=inconclusive; closed graph resource limit"
        return
      let rows := neighborRows edges Z
      let blocks := neighborComponents rows
      progressLine s!"vertices={vertexCoordinates Z}"
      progressLine s!"SCCs={blocks}"
      let counts := rows.toList.map fun row =>
        row.eraseDups.map fun j => (j,row.count j)
      progressLine s!"integerAdjacencyRows(target,multiplicity)={counts}"
      let maxDim := (blocks.map fun b => b.length*rel.length).foldl max 0
      progressLine s!"largestRingBlockDimension={maxDim}"
      if 256 < maxDim then
        progressLine "status=inconclusive; rational block solver resource limit"
        return
      let some basis := ringResolventWeights rel rows |
        progressLine "status=inconclusive; beta-ring resolvent singular"
      let residualOK := ringResolventCheck rel rows basis
      progressLine s!"relation=(beta I-M)u=1; coefficientResidualZero={residualOK}"
      unless residualOK do throw (IO.userError "ring resolvent residual mismatch")
      progressLine s!"basisWeights(denominator,integerPowerBasisCoordinates)={basis.toList.map basisWeightCoefficients}"
      let positive := basis.all fun w => posTest (pO p) (basisWeightVector w)
      progressLine s!"basisWeightsPositive={positive}"
      unless positive do
        progressLine "status=inconclusive; this graph has no positive resolvent witness"
        return
      let some (rate,u,precision) := roundedRingWeights p edges Z basis |
        progressLine "status=inconclusive; checked dyadic proposal budget"
      progressLine s!"dyadicPrecision={precision}; rate={rate}; rationalWeights(denominator,integerNumerators)={basisWeightCoefficients u.toArray}"
      let D := { base with Z := Z, s := rate, u := u }
      let checkCount := (2*base.B+1)^rel.length
      if maxCheckVectors < checkCount then
        progressLine s!"status=constructed; full checker not run; vectors={checkCount}"
      else
        progressLine s!"accepted={neighborCheck p D}"
      progressLine s!"elapsed={(← IO.monoMsNow)-started} ms"

end Implementation.Substitutions

