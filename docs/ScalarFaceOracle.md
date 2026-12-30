# Linear Face Oracle Schema (`linear`)

Run from `RavelLeanLib` via `.lake/build/bin/face-oracle INPUT.json`. Add an optional `"linear": { ... }` object at the top level of the request to receive `"linear": { ... }` in the JSON response. All arithmetic is exact in `ℤ` and `ℚ` inside compiled Lean 4 code.

## Request fields inside `linear`

- `axis` (`Nat`, default `0`): pivot coordinate for balanced Wilson quotient representatives (`balanced`).
- `weights` (`List Int`, default `[1, ..., 1]`): strictly positive integer linear functional breaking or preserving ties across predecessor axes in finite-survival pulse DAG runs.
- `primes` (`List Nat`, default `[]`): distinct auxiliary prime moduli.
- `precision` (`Nat`, default `1`): residue depth `p^precision`.
- `continuation` (`List Nat`, default `[]`): extra substitution actions appended when building determinant/adjugate level tables.
- `pairs` (`List [Nat, Nat]`, default `[]`): pairs of track indices (seed-hit occurrences or `offsets`) to compare step-by-step via exact rational inverse matrix replay.
- `offsets` (`List (List Int)`, default `[]`): extra fixed-numerator displacement probes appended to tracks.
- `targets`, `via`, `sheets`: pulse cell target indices, intermediate via-cell indices, and sheet indices (`sheets` defaults to `[0]`).
- `dag` (`Bool`, default `true`): include full parent DAG nodes and cross-run `joins` when `true`; omit for linear-memory counting (`dag: false`, tested past `137,846,528,820` ordered paths on a `21×21` grid).
- `generators` (`List (List (List Int))`, default `[]`): optional custom unimodular transport matrices (one per alphabet axis); when omitted, standard symplectic/shearing `SL(h, ℤ)` generators are constructed.
- `scale` (`Int`, default `1`): integer scaling parameter on default shearing generators.
- `contacts` (`List { left, right, offset }`, default `[]`): finite-survival reversed overlap / first-entry contact partitions.

## Response fields inside `linear`

- `levels`: `{ det, adjugate, places }` integer determinant, adjugate matrix, and prime-power factorizations `[p, e, p^e]` at each chronological action prefix and continuation step.
- `auxiliaryModuli`: `p^precision` for each prime in `linear.primes`.
- `marks` & `pointMarkIds`: mark displacement vectors with their exact level residues (`adjugate * v mod p^e`), auxiliary residues, and `firstNonzero` depth.
- `occurrences` & `pairs`: exact prefix/left/right transport matrices at each substitution level and `ℚ`-matrix relative replay (`moving`, `correction`, `accumulated`, `equal`, `relativePrefix`).
- `generators`: the unimodular transport family used for matrix word products.
- `contacts`: reversed finite-survival overlap graphs verifying `initialWidth == entered + liveMass` without number-field root isolation.
- `runs` & `joins`: per-run `targets` (`count`, `roots`, `via`, `productSum`, `letterSum`, `orderedPairSum`, `representative`, `alternative`, `relative`, `diamonds`, `displacement`, `differenceGcd`, `firstDistinctPower`, `differenceBasis`, `smith`, `imageExponents`, `rootProducts`) and cross-run common-path decomposition (`distinctPaths`, `bySupport`).
- `realization` contains quotient classes (`indexSum`, `normalized`, `stable`, `digits`, `phases`) and per-root transport tensors (`classId`, `integral`, `digits`, `principalTwo`, `phaseDigits`). The serializer uses the same `RealizationData.root` and `RootThread.values` as the [Wilson observations](../Implementation/Substitutions/OracleRealization.lean). The [Face Oracle guide](FaceOracle.md) describes how the root cell indexes a Wilson row and how to check both layers.
