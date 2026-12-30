# Face Oracle

The native Lean executable tracks chronological substitutions, schedules pulse propagation and computes transport over integers and rationals. The command line and the proof library use the same typed root records.

## Build and verify

Run these commands from the RavelLeanLib root.

```bash
bash scripts/build_face_oracle.sh
node scripts/test_face_scalar.mjs
```

The executable links the face, pulse, trace and Tate modules with
[LinearOracle](../Implementation/Substitutions/LinearOracle.lean) and
[FaceOracleMain](../Implementation/Substitutions/FaceOracleMain.lean).
The CLI emits the original root tensors. It does not numerically evaluate a
Yang–Mills measure or solve for a gravitational potential.

## Reading the same roots in Lean

`evaluateLinearData` returns the response and the exact `RealizationData`
used to serialize it. Each `RootThread` carries the run, sheet, root and
target indices, multiplicity, displacement, class and transport matrix.
`RootThread.values` supplies the integral and residue tensors.

[OracleRealization](../Implementation/Substitutions/OracleRealization.lean)
reads those records through the same
[Wilson grid](../Foundations/Substitutions/WilsonTick/RavelWilsonGrid.lean)
and [marked section](../Foundations/Substitutions/WilsonTick/RavelWilsonSheets.lean)
as [common_view](../research/WilsonCommonView.lean). The root-cell index
selects the mesh offset, with the axial separation fixed at three. This is
an indexing convention. The theorem `density_from_root` identifies that
reading with the graph source at any recovery depth. The finite graph
theorem uses the clover target as the screening parameter. Its potential
is unique and positive for a connected graph with positive conductances
and coupling.

In the Wilson workspace, the named target
`Foundations.Substitutions.Evolution.FaceOracleAudit` checks the two
dependency lists in [FaceOracleAudit](../Foundations/Substitutions/Evolution/FaceOracleAudit.lean).
It checks the discrete functions and YM theorems separately. The CLI
regression test checks the serialized tensors.

## Input and base output

Pass one JSON path to `.lake/build/bin/face-oracle`. Required top-level fields:

- `rules`: list of substitution rules (each rule is a list of letter image lists over `0 .. n-1`)
- `actions`: chronological indices into `rules`
- `ideals`: sheets `{ K: [...], cells: [...] }` specifying finite cut ideals
- `queries`: occurrence lookups `{ u: [...], kind: j }`

Optional fields:

- `pulse`: `{ cells, runs, holds, watch?, openings? }` for parallel discrete pulse scheduling
- `linear`: optional object enabling exact `ℤ`/`ℚ` linear aggregation, contacts, prefix replay, Smith/HNF invariants, and Wilson-equivalence quotient realization (see [Linear Face Oracle schema](ScalarFaceOracle.md))

The base response includes `frame`, `records`, and (when `pulse` is present) `pulseDates`, plus optional `pulseSnapshot`, `pulseOpenings`, and `linear`.
