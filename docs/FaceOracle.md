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

## Standalone Oracle and random-access receiver

[OracleMonolith.lean](../research/oracle-monolith/OracleMonolith.lean) contains the executable, the face proofs and the receiver. It uses the Lean toolchain pinned in this repository and imports only standard Lean modules. From the project root, regenerate and run it with

```sh
python3 scripts/oracle_monolith.py
(cd research/oracle-monolith && sha256sum -c OracleMonolith.lean.sha256)
lean --run research/oracle-monolith/OracleMonolith.lean research/oracle-monolith/receiver.json
```

The [receiver example](../research/oracle-monolith/receiver.json) supplies the nonnegative companion recurrence, the columns of an invertible nonnegative integral chart, the head address, the incoming axis, all additional wait sites paired with their measured firing dates, and a local clock vector. Tick zero is the opening of the selected input. The initial ideal is empty. The chart must accommodate the complete four-axis stencil. A five-axis request returns each four-axis view containing the selected axis.

The receiver reads origins by binary carry support. Equal carries admit identical continuations, so the least clock label survives. Clock comparisons use integer trace signatures. During setup the receiver recovers each extra wait against the earlier events and indexes the measured offsets by chart coset and coordinate order. A lookup intersects the masks for the requested point. Setup cost depends on the event list. No intervening cells or route lists are needed.

The example gives a consumption time of `[13,4,1,2]` and a corrected time of `[5,2,1,0]` after removing two waits of `[4,1,0,1]`. Each score is twice the indicated clover reading. The four scores use occupied links, waiting links, waiting links with the selected input masked, and only waiting links entering the receiver. Here the measured marginal is (9 − 7)/2 = 1. The isolated star has score 10/2 = 5. These diagnostic scores use binary link signs. They do not establish an absolute continuum Wilson normalization.
