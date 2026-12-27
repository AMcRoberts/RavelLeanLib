# Exact S-adic face descent

From the RavelLeanLib root run

```sh
scripts/build_face_oracle.sh
.lake/build/bin/face-oracle input.json
```

The build checks the kernel and its comparison proof, emits C in
`.lake/build/face-oracle/` and links the program with Lean's native runtime.
The executable reads one JSON request and writes a JSON response. It needs
neither a Python interpreter nor a Lean elaborator at query time.

## Request

* `rules` is a nonempty array of substitutions. Each substitution is an
  array of nonempty words of zero-based letter indices. The words are
  indexed by the parent letter. Ordinary requests require the same incidence
  matrix and every letter must occur. [Adelic requests](AdelicFaceOracle.md) also support varying nonsingular incidence matrices.
* `actions` lists rule indices in chronological order. The empty list
  selects the initial sheet.
* `ideals` is a nonempty array of objects with `K`, a vector of positive
  box sizes, and `cells`, an array of integer vectors in that box. Every
  cell must have all its in-box immediate predecessors.
* `queries` is an array of objects with `kind`, a letter index, and `u`,
  an integer numerator vector. At depth n the numerator is M^n x.
  Supply JSON integer literals, including for large and negative values.

The array `records` follows the query order, including misses. Each record
contains a sheet bit mask (first sheet is bit zero), a common prefix age
(-1 if any sheet misses), and an array of per-sheet hits. Each hit is
null or contains `origin`, `kind` and the zero-based occurrence `path` in
reverse refinement order. Age measures ancestry, not elapsed physical time.

## Proof boundary

[FaceOracle](../Foundations/Substitutions/Evolution/FaceOracle.lean)
builds the columns of each successive ordered word by adding the previous
columns with multiplicity. At a crossing only one subword needs descent.
[FaceOracleProof](../Foundations/Substitutions/Evolution/FaceOracleProof.lean)
defines the separate specification by full expansion to unit steps.
`checked_observe` proves equality of the complete optional hit for any
finite directive and any seed that passes the downward-closure check.
`local_separability` proves the result cannot depend on both of two
independent incomparable source cells when the directive and box are fixed.

The proof concerns the Lean observation kernel. JSON handling, mask/age
aggregation, code generation and the runtime are outside that theorem.
The native port currently handles explicit directives and numerator
addresses. Compressed directives, certified deep jumps and relative
phase conversion remain in the Python implementation.

To compare this executable with both the Python reference and independent
forward expansion, run the following command from RavelLeanLib in the
standard workspace layout.

```sh
python3 -B ../../../RavelMathPub/research/experiments/causal_sectors/check_oracle.py .lake/build/bin/face-oracle
```

## Passive and active response

[CausalResponse](../Foundations/Substitutions/Evolution/CausalResponse.lean)
compares the two readouts. For two distinct critical roots in the same
chart, let the four source settings be 00, 01, 10 and 11. Their mixed
response is the value at 11 minus the values at 10 and 01 plus the
value at 00. Under a fixed directive and independent seed changes at
those cells, every integer-valued observation of one returned face has
zero mixed response. With all other roots advanced, the earliest
completion indicator has mixed response one at exactly the tick before
ordinary completion and zero at every other tick.

The latter statement depends on the earliest unit-edge schedule. It
does not say that the field selects that schedule. Both observations use
the same two root coordinates. The theorem does not assert that each
legal four-seed family is the dynamical history of the other readout.

[Adelic trajectories](AdelicFaceOracle.md) adds ordered changing-matrix S-adic paths, place-by-place motion and pair comparisons. The native build now also requires PARI development files.
