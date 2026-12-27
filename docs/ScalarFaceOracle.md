# Scalar histories in the face Oracle

Ravel Project, various models

Run from RavelLeanLib. The executable accepts the existing [Adelic format](AdelicFaceOracle.md). Add the optional `scalar` object inside `adelic`. Read `adelic.field.scalar` in the reply. Every extra reference has its own field and recomputed clock.

```sh
bash scripts/build_face_oracle.sh
node scripts/test_face_scalar.mjs
.lake/build/bin/face-oracle research/collision/example.json > /tmp/reading.json
```

The [collision example](../research/collision/example.json) includes cells, the chronological directive, a contact and five legal cuts. The additional request can be as small as

```json
{
  "reference": [0],
  "pairs": [],
  "scalar": {
    "primes": [2,3,5,7],
    "precision": 4,
    "targets": [7473],
    "via": [2962],
    "contacts": [{"left":0,"right":1,"offset":[0,0,0,0]}]
  }
}
```

This snippet is the value of `adelic` for that example. Indices are zero based. Read JSON integers losslessly. PARI checks signs at the largest real root of the selected Perron factor. A smaller field degree can identify different lattice vectors. The integer vectors and all tied roots are retained.

## Reading the example

The last target in run 0 is the upper corner of the axis-2 detector, six steps from the encounter. Its 1,320 controlling paths include 504 through the encounter, cell 2962. All 168 elementary squares close additively. In the default matrix representation 92 have noncommuting ordered products. The integral lattice of differences of the endpoint matrices has 12 nonzero Smith factors, nine ones and three twos. Consequently its image at precision one has dimension nine over the field of two elements and twelve over the field of three elements.

The last `joins` record has 887,205 distinct paths. Runs 0 and 2 share 1,320, run 1 alone supplies 840,840, and runs 3 and 4 share 45,045. The last two runs prepare the same two cells in opposite orders. These are counts of indexed routes, without a probability distribution. The spectral mass proxy did not enter the calculation.

## Address, order and local places

* All options can be omitted. `primes` defaults to an empty list of additional rational primes. Distinct primes only. `precision` defaults to 1. All prime divisors of all prefix determinants are included automatically in matrix readback, local places and the path module. `continuation` may append rule indices to extend the lattice levels alone. This does not advance events or change the occurrence tree.
* For each successive product P, `levels` stores its signed determinant, integral adjugate and `places` triples [prime, exponent, prime power]. `marks` interns signed integer vectors from trajectories, differences, contact offsets and pulse displacements. `residues[level][place]` is adj(P)v reduced modulo that prime power. All rows vanish precisely when v belongs to P times the integer lattice. `firstNonzero` counts levels from 1 and returns −1 for no detection at the supplied levels. These are coherent quotient tests on nested prefix lattices. The unit quotient has no determinant digits. `auxiliary` stores the original coordinates modulo the requested prime powers, in `auxiliaryModuli` order. Those extra readings are separate from the incidence quotient.
* `pointMarkIds` indexes each trajectory point and its increment. `markFieldIds` indexes the two field values of each mark, raw and in the final moving chart before continuation. Match a node's displacement to `marks[].offset`. The existing field table includes exact power-basis coordinates, certified Archimedean bounds and ideal valuations.
* `localPlaces` includes every prime ideal above each selected rational prime p. Set `localPlaces: false` to skip this table. Each entry of `values` aligns with the parent field's value IDs and contains [modulus ID, representative]. The referenced `moduli` row [h, k+eh, H] uses requested precision k and ramification e. H is the ideal power basis matrix with columns expressed in the integral basis. The representative is p^h times the value reduced modulo that ideal power. Divide by p^h to read the original value to absolute ideal precision k. Clearing the denominator this way also covers negative valuation. The `idealRows` matrix is stored by rows, unlike the legacy ideal keys stored by columns.
* `occurrences` follows hit order. Each chronological row contains the original occurrence index, immediate prefix population, and both cuts relative to the expanded word's start. The right cut includes the chosen seed letter. `before` and `after` are the corresponding ordered matrix products. Products use the previous level's word matrices, preserving repeated occurrences without expanding every letter.
* `pairs` runs backwards from the final query to the seed. `firstEqual` and `firstDistinct` are backward step counts, −1 if unseen. For two hits equality includes their letter. Pairs with a fixed offset compare coordinates only. With moving difference x and current incidence M, the preceding moving difference is Mx plus `correction`, the negative of the left-minus-right prefix difference. `accumulated` propagates these corrections and checks reconstruction at every level. Rational entries are [numerator, denominator]. `relativePrefix` compares ordered prefix products as left inverse times right. It is empty at the seed and for untyped pairs.

## Paired first entry

Each optional contact supplies two letters at the final frame and a right-minus-left integer offset v in that chart. It must have positive overlap under the chosen reference. This explores all overlapping child occurrences under the reversed directive, independently of address queries. A supplied contact does not assert that the two letters occur together in a particular infinite tiling.

For prefix populations a and b, the child offset is Mv+b−a. The accumulated `prefixDifference` evolves by multiplication by M followed by addition of a−b. Each state stores the two labels, offset, depth, exact width and multiplicity. Coincidence means equal labels and zero vector. The first such node is terminal, including at depth zero. Noncoincident last-level nodes are `survivors`. The Oracle checks every local width partition and total first-entry mass plus surviving mass. `initialWidth`, `enteredFraction`, widths and conditional edge weights are exact power-basis coefficient lists in the reference field.

All indexed edges remain, including parallel edges. Their cut products L and R transport a relative reading X to L⁻¹XR. At a merged state `relativeSum` includes every arriving path with multiplicity. `constant` says whether all arriving relative matrices agree. A common nonidentity representative can still be constant. This is a test in the chosen matrix representation.

## Joint pulse histories

`targets` and `via` index pulse cells. `sheets` defaults to [0]. Each selected sheet must admit all requested pulse runs. Unheld runs use validated parallel dates as a topological order. The Perron clock separately maximizes weighted arrivals over active predecessors. A live source starts at weighted time zero. Precompleted targets have zero paths. Holds have no assigned Perron duration and are rejected in this mode. The existing unit-tick sweep still supports holds without Scalar pulse targets.

* `runs` is sheet-major, then preparation-major. `nodes` keeps the target ancestor region, each node's maximizing [parent, axis] edges, one maximizing displacement and the number of attaining paths. Follow parent edges from the target for its exact controlling past. Equal-date roots remain separate in `roots` as [cell, multiplicity, displacement]. `via` counts routes through each requested cell independently. A path can pass through several.
* `joins` counts distinct ordered edge paths across the requested runs for each target. Its `bySupport` rows are [list of run-table indices, count]. A backward sweep intersects the supporting runs with each successive edge and root. It never splices two paths merely because they visit a common vertex. Recombining support counts must recover each separate run's total. Setting `dag: false` omits nodes and joins. The number of support subsets can grow exponentially in the number of preparations.
* `diamonds` rows are [lower, first arm, second arm, upper, first axis, second axis, commute flag]. Only complete tight squares are included. `letterSum`, `orderedPairSum` and `productSum` sum over all attaining paths. Entry (i,j) of the pair matrix counts occurrences of i strictly before j. Ordered products multiply on the right along each path.
* For four letters the default matrices are I + scale times the rank-one generators of [FirstEntryContraction](../Foundations/NumberTheory/AbelianSurfaces/Scalar/FirstEntryContraction.lean), in paired coordinate order. `scale` defaults to 1. Other alphabet sizes use a nearest-neighbor alternating pairing on the coordinate basis. `generators` overrides these choices with one integer matrix per letter of common positive size and determinant ±1. This restriction on the observer matrices does not restrict substitution determinants.
* `representative` is one path product. `alternative` is a distinct witness if any exists, otherwise empty. `relative` is the first inverse times the second, or identity for a constant nonempty family. `differenceGcd` measures the common divisor of all product differences. `firstDistinctPower` lists [p, first distinguishing exponent], −1 for a constant family.
* `differenceBasis` lists integral Hermite basis vectors of the lattice spanned by path-product differences, using row-major coordinates. For each incoming branch the previous lattice is multiplied on the right by its generator. Differences between branch representatives complete the span. `smith` lists its positive Smith factors. `imageExponents` gives [p, list of log-base-p image sizes] for reductions modulo p through p^precision. The exponent at j is the sum over factors s of max(0,j−v_p(s)). This measures the generated module, not the number of distinct path products.

## One quotient and Tate reading

The native field now includes `scalar.realization`. The bridge is in [OracleRealization.lean](../Implementation/Substitutions/OracleRealization.lean). The Oracle build checks this file against the project's compiled translation, stable lattice and abelian-surface modules. The native and proof paths share the [integer digit functions](../Foundations/Substitutions/Evolution/FaceTate.lean). All indices into tables start at zero.

### Which histories coincide?

In the project's common-matrix family with context ctx, use the ambient real space times the full inverse limit of incidence residues. The map `stable` instantiates the stable lattice quotient with the actual phase projection, period subgroup and graph of the zero-index lattice. It does not assume an isomorphism. `stable_exact` proves the kernel equality for this construction. `representative` subtracts an integral lattice shift from a phase. `section_project` proves this operation returns a representative of the given quotient point, including points outside the integral orbit.

For an integer displacement v let h be its coordinate sum. Normalize the positive right Perron vector u to have sum 1. Set qᵢ = ceil(h uᵢ), then adjust q at the chosen `axis` (default 0) by h minus the sum of q. The native program compares algebraic numbers exactly at rounding boundaries. `normalized_eq` proves this formula for the quotient section. `class_by_sum` proves that the **integral orbit** identifies precisely displacements with equal h. This is a statement about differences of positions in the translation group. An infinite word, its distinct ordered histories and a complete preparation are richer data.

* `markClass[i]` indexes the class of `scalar.marks[i]`. Each class records `indexSum`, `normalized` and the exact power-basis coefficients of the stable representative `stable`, the projection of q along u into the kernel of the Perron length. At every depth the finite coordinate is the class of q in the incidence quotient. `address_rep` and `address_read` identify these as two coordinates of the same representative.
* `perronRight` gives u. `axis` changes the choice of section. Keep it fixed when comparing digits. `primes` includes the requested probes and determinant primes of both the directive and reference. `digits` in a class is q reduced modulo p^precision for each listed p.
* For a reference product M and level k from 1 through `precision`, let D = det(M^k), e = v_p(D), and c be the inverse of D / p^e modulo p^e. Each `phases[k-1]` entry is [p,e,c,c adj(M^k) q mod p^e] for a prime dividing D. These are the cleared characters on the quotient representative. An empty list is the correct unit result. The separate integral Tate coordinates still exist in that case.
* The quotient uses the selected **reference** product, even when the sampled trajectory came from a mixed directive. Its levels are powers of that product. The earlier `levels` table remains the ordered prefix products of the actual directive. The infinite coding theorem applies to compatible Pisot families under the project's hypotheses. General mixed directives give reference-chart calculations. A successful numerical evaluation is not a proof of these family hypotheses.

### How a detector reaches the surface

At every target the reverse traversal sums the ordered products separately for each maximizing root. Those matrices are `rootProducts`, in the order of `roots`. Their sum must equal the independent forward `productSum`. This matters when several different origins tie at a receiver. Advancing two roots in different orders can also give the very same record.

Each `rootThreads` row names `runIndex`, `targetIndex`, `rootIndex`, the displacement `mark` and its quotient `classId`. Let X be that root's ordered matrix sum. The following outputs use this same X and q.

* `integral[b]` is qᵦ X. This finite integer matrix specifies all p-adic precisions. `digits[i][b]` gives its entries modulo primes[i]^precision. Lower levels are obtained by reduction. For a four-by-four transport these are coefficients in the ordered Tate basis. `observed_digit` evaluates them on actual torsion points and then applies the stable quotient. `observed_drop` proves multiplication down the tower. `observed_projected` identifies this thread with the project's first-entry reading at any projection stage.
* `phaseDigits[k-1][i][b]` multiplies the corresponding normalized phase coefficient by X modulo p^e. `coded_tate_reading` proves the resulting formula for the difference of two points on the infinite S-adic coding orbit at separation h. It lands in the actual ordered orbit quotient at any stage m. `phase_stable` carries it to the stable Tate layer.
* `principalTwo[i][b]` is qᵦ times (X − X₀₀ I) modulo p². The exponent two is a torsion level at **every** listed prime. The principal frame fixes the ordered basis tuple at this level, so its orbit kernel consists exactly of multiples of the tuple. `executable_quotient` proves equality of these executable codes is equivalent to equality in that geometric quotient. This does not decide equality in the eventual kernel.
* `dimension` is the size of the transport matrices. The surface specialization uses dimension four and the paired basis order. Other sizes retain integral tensors and finite reductions with an empty `principalTwo`. The size of the substitution alphabet and the size of the transport matrix are independent.

The Lean statements quantify over the actual surface and its first-level torsion setup. They do not infer a unique abelian surface from a word. The code provides basis coordinates, so the same reading can be evaluated on any such setup. Beyond the universal level-two test, determining which threads die in a particular eventual orbit kernel requires the surface action. `realized_iff` describes the exact condition. Equality of a quotient address alone does not enforce equality of X.

### Reproducing the distinguishing example

In the [frame-three response](../research/collision/example.out.json), select `targetIndex = 8` under `adelic.field.scalar.realization.rootThreads`. Runs 1 and 3 have h = 116 and q = [66,30,14,6]. Their `principalTwo` arrays differ at 2, 3, 5 and 7. For p = 2 every row is zero in run 3 and every row is nonzero in run 1. Runs 3 and 4 have identical readings. These statements use the selected ordered transport, including its multiplicities. They do not identify different physical universes or demonstrate communication between preparations.

## Checks and limits

The signed transport laws also use [PrimeReadback](../Foundations/Substitutions/AdelicSadic/PrimeReadback.lean), [PrefixLift](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixLift.lean) and [ExitCarrier](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ExitCarrier.lean). The Lean proof checks the mathematical connection and the shared integer entry formulas. PARI field construction, root isolation, path enumeration, JSON and native execution remain outside the kernel. The regression suite independently enumerates the 1,320 products, checks a 137,846,528,820-path grid by binomial counts, and checks the quotient and Tate coordinates across precision changes, ties, negative addresses and nonunit determinants. Run `node pilot.mjs --coherence --scalar` in research/collision to replay all four fixtures.

The exact matrices can grow rapidly with expanded word length. Finite observations do not certify an entire infinite directive or a geometric fibre permutation. A transport difference rank is not the arithmetic carrier rank of an abelian surface.
