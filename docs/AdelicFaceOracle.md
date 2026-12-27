# Adelic trajectories in the native face Oracle

Run `bash scripts/build_face_oracle.sh` and then
`.lake/build/bin/face-oracle request.json` from the Lean project.
The Linux build uses Lean, GCC, AWK at build time, and PARI
(`libpari-dev` with GMP). Set PARI_PREFIX to a local installation or
extract the package under .lake/build/face-oracle/pari/usr. The embedded
GP kernel runs in the native process. No external interpreter or network
is used for a query. PARI is a third-party GPL dependency.

The ordinary [address query](FaceOracle.md) still returns records, masks,
ages and occurrence indices. Enable the new output with this additional
top-level object (indices start at zero).

```json
"adelic": {
  "reference": [0],
  "extraReferences": [[1], [0,1]],
  "pairs": [[0,1]],
  "windows": [[0,0,3], [0,3,6]]
}
```

This example needs two rules, at least two hits and six actions.
Only reference and pairs are required. Use an empty list of pairs for
individual tracks. Track indices enumerate hits in query order and then
sheet order, skipping misses. A pair appends a difference track with
the left track minus the right at every frame. A window is a track
index and an inclusive start and end frame. Difference tracks also
support windows. Pair up successive windows to compare them. An odd
last window is still measured.

## S-adic chart

Order actions chronologically. If M_t counts occurrences in the rule
used in step t, set P₀=I and P_{t+1}=P_t M_t. A hit supplies a path
in reverse time. The Oracle replays the selected indices. If d_t is
the population of the word strictly before the selected occurrence,
then the numerator satisfies

    u_{t+1} = u_t + P_t d_t,      x_t = P_t⁻¹ u_t.

The code checks the recovered seed address and type. The ordinary
request uses the original common-matrix check. Adelic requests can
also use varying invertible incidence matrices. No commuting or
common eigenvector assumption is used to form the products.

A nonempty reference lists rule indices specifying an ordered product A.
The code requires an irreducible nonnegative, nonsingular reference,
takes its positive Perron eigenvalue β and a left Perron vector ℓ
normalized by ℓ₀=1. Each field uses K=Q(β) with its own normalization.
When deg K is smaller than the alphabet size, ℓ is a projection and
zero distance in K need not mean identical lattice addresses. Original
numerators are retained. Extra references measure the identical paths
in other fields in the same invocation. A varying directive need not
have a canonical single field. The references describe the requested
finite products, without claiming a stationary limit for the directive.

## Output dictionary

* `adelic.matrices`, `reference` and `tracks` give matrices, chosen
  actions for A and the provenance of each series. `points` contains
  [frame, numerator, preceding numerator] in track-major order. There
  are frame+1 rows per track, starting at the seed. At zero the preceding
  numerator equals the current one.
* `adelic.field` is the primary profile. Each entry of `extraReferences`
  has its own reference and field. All indices below are local to a field.
* `polynomial` lists the minimal polynomial in increasing degree.
  `lengths` contains ℓ as power-basis coefficient vectors. Each rational
  is [numerator, denominator]. `beta` indexes the β entry in `values`.
* `embeddings` lists one center [real, imaginary] per real root and
  upper-half-plane root. `radius` is a common rational isolating radius.
  The lower-half-plane place is obtained by conjugation. `perron`
  indexes the expanding physical coordinate. A value at a place is
  exactly its coefficient polynomial evaluated at the specified root.
* `primes` lists [rational prime, ramification index, residue degree,
  HNF columns] relative to `integralBasis`. Separate ideals over the
  same prime stay separate. Each `values` entry is [power coefficients,
  squared modulus intervals, sparse [prime index, order] list, zero flag].
  Divide interval endpoints by 2^64. These are outward enclosures.
  A nonzero element has order zero at every omitted finite place.
  A zero has order +∞ everywhere. The absolute value extending |p|=1/p
  is p^(−order/e). The product-formula convention instead uses
  p^(−f order) with complex moduli counted twice.
* `samples` aligns with points. Each row indexes four values, in order
  ℓu_t, ℓx_t, ℓ(u_t−u_{t−1}), ℓ(x_t−x_{t−1}). On a difference track
  they give separation and relative motion. These are discrete
  increments per refinement, without assigning a physical duration.
* `windowSamples` gives [position ID, increment ID] at each frame of
  each window, using P_t⁻¹(u_t−u_start). This subtracts a transported
  starting point at the current frame. The first increment is zero.
* `motionHeight` and `windowHeight` give rational lower and upper
  bounds for the product of the step costs below. `motionOrder`
  compares each requested pair. `windowOrder` compares windows 0/1,
  2/3, etc. Values −1, 0, 1 mean lower, equal, higher. Code 2 means
  the certified intervals overlap without proof of equality. It
  must never be counted as a tie.

## Arithmetic and detector

For a projected moving-frame increment z use the squared multiplicative
height raised to the field degree. Its finite factor is the square of
the norm of the denominator ideal. Multiply by max(1,|σ(z)|²) for each
real embedding and its square for every conjugate pair. Zero has cost
one. This choice is a diagnostic, not a compulsory time law.

The backend uses rational simultaneous root iterations with dyadic
rounding only to propose centers. Taylor coefficients must certify
linear-term dominance on every disk, with disjoint disks covering
all roots. It checks the real count by Sturm and the Perron vector
by positivity. Field elements and the prime-ideal factorizations are
computed by PARI. Root bounds, positivity, and motion comparisons
use rational inequalities. Large degrees, long paths or difficult
factorizations may exceed the resources of this implementation.
This is a finite trace, not the billion-level jump algorithm.

FaceTrace.lean proves the local address displacement. FaceOracleProof.lean
compares the base lookup with expansion. MovingReference.lean proves
the translation invariant and the cancellation of prior chart factors.
MotionVote.lean proves balance for exchangeable comparisons. The GP
backend, FFI and experimental census are outside the Lean proof.

## Native pulse runs

An optional top-level pulse object has cells (distinct numerator
vectors), runs (lists of indices to fire first, in legal order), and
holds (one list per run, empty or containing the single cell to defer
once when ready). pulseDates gives cell dates in input order. The first
seed supplies the initial oriented faces. Zero means precompleted,
and each subsequent tick fires the parallel ready layer. A hold on an
already completed or absent cell is rejected. This operation assumes a
finite region that can be completed from the specified seed.

Optional adelic.offsets appends fixed-numerator displacement tracks
after hits, before pairs. These are coordinate probes, not assertions
that an occupied face exists at the offset.

The optional pulse.watch array lists [cell index, incoming axis] pairs. pulseSnapshot records these slots after the specified completed cells of each run and before automatic advancement.

Optional pulse.openings lists [cell index, outgoing axis] pairs. pulseOpenings returns one Boolean per listed face and run, true for absent before the first automatic layer and present afterward.

## Scalar history mode

Add `"scalar": {}` inside `adelic` to enable the [Scalar history and
finite-place extension](ScalarFaceOracle.md). It works on the same native
executable and each requested reference. Omitting the key preserves the
original response. An [example request](../research/collision/example.json)
uses the frame-three collision with five preparations.
