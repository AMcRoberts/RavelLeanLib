# Scalar geometric endomorphisms and return at weight two

**Ravel Project, various models**

See [surface arithmetic and discrete occurrence](SurfaceOccurrence.md)
and the [geometric period argument](CriticalPeriod.md) for the subsequent steps.

The public import is `Foundations.NumberTheory.AbelianSurfaces.Scalar`.
The main theorem in the namespace of the same name is `scalar_return`
in `Scalar/Assembly.lean`. It is a theorem about finite-column diagrams.
It has no input asserting modularity, a nonzero proper section, or the
existence of the eigenvector it produces. It still requires the diagrams
and the arithmetic comparison data. An instantiation of those data for an arbitrary
abelian surface remains open here. See [Betti realization](BettiRealization.md) for the geometric construction.

The roadmap is the [December 11 draft on modularity of abelian surfaces](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces).
The relevant source labels are `dac:main`, `prop:scalar-two-taylor-return`,
`lem:asmp-five-directions`, `dgs:arithmetic`, and `dgs:exclude`.
The proofs here are independent Lean derivations of parts of that argument.
The source manuscript is a research draft and is not imported as a theorem.

## What the assembled theorem proves

Take a Noetherian integral domain R, a proper ideal I and a family of
common tests indexed by T. Record their action on the singleton columns
in C and their action on each original generator followed by horizontal
and quotient readings in A and q. Assume the data of `ArithmeticPoint`
occur on every nonempty principal open, and the finite models of
`Diagram` are available over the successive quotients by I^(j+1).
With the coefficient-layer, support and primary hypotheses shown in
`scalar_return`, the output is a nonzero vector of the proper module U
annihilated by the old character ideal.

1. **Separate the character.** In an Artin algebra powers of the
   character ideal stabilize. Applying Nakayama to a stable power gives
   a projector congruent to one on the desired primary and killing the
   unwanted modules. Commuting idempotents on the primary project a
   quotient lift into the literal horizontal kernels. A generalized
   horizontal eigenvector would not suffice.
2. **Keep all equations together.** A coordinate of the enlarged source
   is indexed by a test and an original generator. Each generator has
   its own singleton equations. The horizontal equations are imposed on
   the total vector. The projector and a horizontal lift give a tensor
   solution on a determining fibre.
3. **Avoid division at the center.** Starting with the standard basis,
   let P be the current columns and r the next equation. When
   c = r(P_k) is nonzero replace each P_j by c P_j − r(P_j) P_k.
   These columns satisfy all processed equations. On their common
   kernel the operation multiplies by c. The product of the pivots is
   nonzero in the domain. On a determining point where this product
   survives, some column has nonzero quotient reading. This avoids the
   draft's two separate minor selections. The pivots need not be units
   at the center.
4. **Find a finite jet.** Krull intersection gives the first order at
   which that quotient coordinate survives. Reduction retains every
   singleton and horizontal equation. The compact arrow is used only
   on this jet. Its commutation with the tests and the actual singleton
   matrix entries make its value on the constructed vector zero.
5. **Lift through the resolution.** The first correction uses vanishing
   of the singleton obstruction. Each successive correction pushes the
   error to a higher column. Termination follows from the finite
   filtration. A second correction argument proves that a closed class
   with zero leading term is a boundary. Thus every lifted horizontal
   discrepancy is a boundary. The finite comparison square and first-face
   identities give one nonzero finite image killed by all faces.
6. **Descend to the residue.** Reduce until the last nonzero layer,
   where injection on the adjacent terms detects the zero boundary.
   Selecting one nonzero coordinate gives a residue vector in the common
   kernel. Lift through the proper support row and take the last nonzero
   power of the old character ideal. This gives the simultaneous
   eigenvector.

## Supporting results and scope

* `Coefficients` and `Support` prove exactness, injectivity and the
  connecting-map argument from short exact sequences of cochains.
  They also select a finite list from actual test words which spans after
  specialization. `ExactLift` constructs a contraction modulo the maximal
  ideal and lifts exactness of finite free three-term complexes over
  local coefficients and arbitrary subsequent base change. These lemmas explain how to supply the
  corresponding inputs of the assembly. The assembly has not been
  instantiated with geometric complexes.
* `RankLift` constructs a lifted eigenbasis from the annihilating
  polynomial and a simple residue eigenbasis. `RankDetermination`
  recovers a polynomial identity from a separating collection of jet
  readings. These work even when nilpotents are present.
* `FiveDirections` and `Arithmetic` prove that the filtered primitive
  eigenrow required by a matching shifted singleton is impossible on the
  indicated open. This uses the Vandermonde determinant and the five
  primitive minors. The argument that a geometric character match
  produces such a filtered row remains necessary.
* `pairing_only` in `Alternating.lean` classifies
  the full six-coordinate alternating eigenrow annihilating a high
  wedge. It is proportional to the pairing. `alternating_exclusion`
  proves it vanishes if it kills the inverse pairing line **or** is
  decomposable. In the latter case the Plücker relation gives the
  result. `high_plane_rank` deduces that an equivariant surjection
  onto a two-dimensional representation has rank two on the high
  plane. The target action is an arbitrary two-by-two matrix.
* `Toric` and `Determining` give joint density for the two toric
  eigenvalue patterns on an open coordinate chart. They require an open
  coordinate map and faithful continuous evaluation. The actual
  deformation ring has not been shown to have those coordinates.
* `ManyDirections.no_row` replaces a single cyclic vector by the
  collection of wedges of high-plane rows in dimension 2g. It handles
  the repeated multiplier using differences of internal coordinates,
  then kills their common value by the primitive condition. It requires
  simple cross products away from the multiplier and g nonzero in the
  coefficient field. This does not prove higher-dimensional modularity.
* `FieldReturn.lean` proves `descend_eigen`.
  The joint eigenspace descends through any field embedding, even for
  infinitely many tests, provided the source is finite-dimensional.

## Outstanding steps for the general theorem

The current endpoint does not start from an abelian surface. In particular
there is no Lean construction yet from the surface of the auxiliary
arithmetic chart, the marked dyadic comparison, the finite Hecke action,
the primary quotient or the analytic and compact coefficient systems.
The crucial point hypothesis still contains the absence of the singleton
character, the idempotence of the shifted horizontal operators on the
primary, and a detected quotient vector. The linear algebra propositions
alone do not give their geometric provenance.

The next direct connection in the draft is the filtered-period comparison:
given an actual competing singleton, construct the nonzero alternating
row, derive primitivity or decomposability, and transport the high
filtration to the primitive wedge. This must be done before using
`no_shifted_row` to supply exclusion. After an actual proper section is
obtained, cuspidality, spin transfer, solvable descent to Q, and the
compatible system at all coefficient primes including monodromy remain.
No new external-result axiom is used to stand in for these steps.

## Build

From the project root run `scripts/build_scalar_return.sh`. Set
`REBUILD=1` for a clean recompilation of the scalar modules. The build
runs `scripts/ScalarAxioms.lean`, which inspects the imported namespace,
checks the presence of `scalar_return`, rejects declared axioms and
fails on theorem dependencies outside propext, Classical.choice and
Quot.sound. The count includes generated theorem declarations. It checks
kernel dependencies, not whether the displayed hypotheses hold for a
particular surface. The normal surface library build runs the same audit.

## Based comparison and Adelic coefficients

The public namespace `Scalar.TraceComparison` implements the matrix
portion of `dmt:identify`. In dimension n, use n² based words. Given
a spanning image, `select_nearby` selects the words at the center
and retains them on one neighborhood by continuity of the Gram
determinant. It does not require that the entire family be irreducible
in advance.

The trace Gram matrix of A is G(i,j) = tr(Aⱼ Aᵢ). The readings of
X are tr(X Aᵢ). An invertible G makes synthesis from the Aᵢ an
isomorphism. Equality of the pair readings determines the same
coordinates in the second image. The triple readings determine the
multiplication table. The resulting map on the full matrix algebra
is conjugation, proved by taking one nonzero column of an image
matrix unit. Mixed readings therefore give a single conjugator for
all tested matrices. This generalizes the based-probe idea from
`Substitutions/WilsonTick/BasedReturnProbes.lean`. The proof works
over arbitrary fields and does not import Wilson dynamics.

With equal multipliers, pulling the second form back gives a form whose
ratio with the first commutes with the entire image. The commutant
calculation shows the ratio is scalar and nonzero. `orthogonal_iff`
transports orthogonality. `transported_rank` and `adelic_rank` apply
the earlier high-plane theorem in the transported basis. A rank-two
quotient need not split into two eigenrows.

There are two coefficient comparisons.

* `integral_frame` and `compare_places` use all powers of a proper ideal
  in a Noetherian local ring. Representatives may change with the power.
  Invariance of characteristic polynomials and Krull intersection recover
  exact traces. Topological generation and continuity extend the resulting
  identities to every element of each based local group.
* `adelic_frame` imports the existing power-basis representation and
  completed finite-place family. `sameReading.of_paths` directly reuses
  the project's completed prefix-suffix path separation theorem.
  `tower_valid` and `dyadic_frame` use `Spectral.CompanionAdelicFamily`
  to supply the validity and separation proofs on the full coefficient
  lattice modulo successive powers of a rational prime, including 2.
  The common denominator can depend on the test. This does not require
  the determinant to be a nonunit. The lattice modulo p to all orders is
  distinguished from a single chosen prime ideal of a number field.

The source dependency is real, but has a precise boundary. A four-letter
incidence action is not automatically the Galois action on a Jacobian.
The observer experiment constructs that separate variety as the Jacobian
of y² = xg(x). Its point counts give individual characteristic polynomials
at good primes. They do not by themselves label the required mixed words.
The next arithmetic input is a common finite quotient for both actions
and matching spherical readings on its specified conjugacy classes,
together with the central spanning and local-generation results.
The bundled Alpöge/Claude compact project has its own Galois and Hecke
theory for CM fields and split places, under Lean 4.35. Its code is
not imported into these Lean 4.33 proofs. No theorem of that project
is assumed as an axiom.

## Spherical identification in the scalar branch

The December 11 manuscript uses Proposition `dmt:identify` to transport
the based local representations before testing the shifted filtration.
The Lean entry point for the comparison is
`TraceComparison.spherical_identification` in `Scalar/SphericalIdentification.lean`.

At every order the two integral actions must factor through the same
group, with equal characteristic polynomials on the chosen samples.
The finite search tests whether the prescribed products of two and three
basis elements and all mixed local products are conjugate to powers of
these samples. The search returns a function recording a sample, a power
and a conjugator for every word. The converse in `table_complete` proves
completeness relative to the supplied finite pool. A failed search only
reports a miss in that pool.

The characteristic polynomial determines all power traces by the
adjugate coefficient recurrence in `PowerTrace`. This works even over
nonreduced commutative rings and uses no division by the exponent.
The witnesses may change with depth. Krull intersection over the proper
ideal of a Noetherian local ring converts these comparisons into exact
word equalities. After specialization one needs a nonsingular Gram
matrix, nondegenerate alternating forms with equal multipliers on the
basis, and continuously represented local groups with the specified
dense generating subgroups.

`solveFrame` starts with the matrix units and imposes one entry of
BᵢX − XAᵢ at a time. For each nonzero pivot it subtracts the pivot
column multiplied by the ratio of residuals. Every solution is reproduced
from the surviving columns with its original coordinates. The first
nonzero column therefore exists when the word identities give a frame.
The scalar centralizer theorem forces this particular column to be
invertible. Its action descends to each isotropic middle quotient and
its exterior square restricts to the entire kernel of contraction.
The algorithm uses vectors for stored columns. Run
`lake env lean scripts/ScalarRuntime.lean` after the scalar build.

The code does not construct the donor Galois representations, prove
prime coverage at every order, or construct the Hecke actions on
the analytic windows. The automorphic source and global descent in
`dac:main` and the full four-case theorem `thm:all-surfaces` remain
unproved here. The runtime algorithms accept explicit arithmetic data.
The comparison proofs use standard classical Mathlib foundations.

## Old tame characters and inertia

The manuscript's `cor:native-old-character-comparison` compares the
specializations of a single integral module. The new declarations are
in `Scalar.OldCharacters`. The project precedent is the compatible
character argument in `PisotAutomorphic_v2.lean` and
`NakaishiStrict_v127_candidate.lean`, section 137. Here the modules vary
with the order and the maps go from a finer quotient to the common
residue quotient. The argument constructs those maps directly.

* `liftCoordinates` inverts (a,b) ↦ (a/b,ab) on a group killed by 3^k.
  Its exponent is (3^k+1)/2.
* `deckEquiv` identifies the integral character quotient of the regular
  module on H × J with the module of J-coordinates. It sums the sheet
  values weighted by χ and lifts at the identity sheet. No averaging by
  the group order is required. `specialize_act` and `specialize_mul`
  transport every deck-equivariant operator and its products.
* In reduced characteristic p, the characters of a p-group reduce to
  one by Frobenius injectivity. `common_reduction` proves equality of
  the defining submodules after adding IM. `intertwine` transports the
  action of each commuting integral operator. For a finite module and
  I contained in the Jacobson radical, Nakayama gives simultaneous
  nonvanishing. A compatible representative works modulo every I^(k+1).
  `select` finds such a representative given a nonzero invariant reading
  killed by I and a spanning list. On free cells `cell_survives` supplies
  it directly. Character independence is asserted at residue precision.
* `inertia_charpoly` proves that W and W(1 + N Q(N)) have the same
  characteristic polynomial when N is nilpotent and commutes with W.
  The adjugate argument works over integral domains. `spin_inertia`
  handles a basis change and arbitrary Weyl ordering. `integral_spin`
  descends the polynomial to the coefficient image by joint separation
  of the characteristic-zero readings.

The geometric input still required is the actual localized Betti module
and its common Galois and Hecke actions. The inertia descent requires
separating captures with the prescribed Weil action. Identifying those
captures using local representation theory is separate from the
polynomial calculation above.

## Removing ordered Taylor levels

This section follows `prop:native-taylor-augmentation` in the manuscript.
The namespace is `Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor`.
The two principal conclusions have different inputs.

### From chamber projection to an integral comparison

* `Taylor.augment` in `TaylorCells.lean` sums the sheets
  of a lifted attaching map. An incidence labelled by d reads sheet
  g d. Right multiplication permutes the finite sheets, so the sum
  recovers the original incidence exactly. The calculation works for
  rectangular maps. It preserves chain identities, commuting squares
  and images of projectors. `TaylorCosets` constructs the inverse on
  cosets by replacing x with x s(π(x))⁻¹ using a section of the diamond
  map inside the translation intersection. `sum_descends` keeps all
  multiplicities.
* `TaylorChambers` places the reciprocal pairs at opposite corners of
  a square. The eight oriented edges give the eight orders. The first
  root and the product of the first two determine the oriented edge.
  `search_exact` proves correctness of the executable decoder for
  injective root labels.
* `TaylorProjection` and `TaylorPrimary` construct the projector. For
  each of the seven other chambers select a translation T whose
  readings a and b differ. With m the least power of three at least
  the residual dimension, use (Tᵐ − bᵐ)/(aᵐ − bᵐ). Frobenius kills the
  nilpotent contributions and preserves the difference of distinct
  readings. The product fixes the selected generalized chamber and
  kills the others. `projection_primary` proves the range and
  idempotence on the supported sum, including the zero module.
* `TaylorTrace` and `TaylorAugmentation` use the orbit sum as inverse
  to projection from the invariants. The factor eight is a unit in
  characteristic three. `fromPrimary` constructs the orbit data from
  the supported generalized eigenspaces and their Weyl transport.
  `integral_taylor_comparison` uses the cohomology coordinates of
  adjacent degrees. Its conclusions are surjectivity in one degree
  and injectivity in the next after any coefficient change. Applying
  the comparison in consecutive degrees supplies both directions.
* `TaylorCone` writes out the mapping cone with blocks [a f; 0 −c].
  `ExactLift` constructs the integral contraction. For consecutive
  differentials A and B, lifting a residue homotopy gives U = AH + GB
  with unit determinant. Since BA = 0 every positive power of U has
  the same form. Cayley–Hamilton with unit constant coefficient puts
  the identity in this form too. This equality survives every ring
  homomorphism without a flatness hypothesis.

The geometric application requires the free lifted-cell models,
the torus representatives and compatible operators, the supported
Weyl action, and a realization of the cycle readings as the specified
pullback and projection. These identifications for the localized
Betti complexes and the passage to the compact tower remain outside
this calculation.

### From joint spherical samples to the strict frame

`TaylorFrame` and `TaylorSimilitude` work over a commutative coefficient
ring which may have nilpotents. A square basis of words modulo the
residue ideal lifts because its coordinate determinant is a unit.
Lift the matrix units E(j,o) in this basis and use the same coefficients
on the second system. Their columns at o form the change of basis.
Equal traces on products imply the intertwining equations by the
nondegenerate trace pairing with matrix units. Equality in the fixed
residual frame makes the column matrix reduce to the identity. The
ratio of the two forms commutes with the spanning action, so the
multiplier is a unit reducing to one.

`strict_from_tables` derives the trace condition using successful joint
sample tables at every precision over a Noetherian local ring. It
requires the two representations, the fixed residual identification,
the spanning words, a common form and multiplier, the finite quotient
factorizations, coverage, and equal sample polynomials. The theorem
does not construct the Galois representations or prove the distribution
of primes. The executable finite procedures are distinct from the
existence proofs which use classical Mathlib.
