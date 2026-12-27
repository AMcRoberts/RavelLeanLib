# Cuspidal occurrence, orbit Taylor diagrams and rational Frobenius

**Ravel Project, various models**

This continues the scalar branch of the [December 11 manuscript on modularity of abelian surfaces](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces).
The source labels are `prop:scalar-two-taylor-return`, `dac:main`,
`prop:classical-section-spin` and `prop:scalar-two-solvable-descent`.
The public import is `Foundations.NumberTheory.AbelianSurfaces.Scalar`.

See [orbit realization and the packet argument](OrbitTransfer.md) for the subsequent cohomology and spectral constructions.

## Main result and scope

The main declaration is
[`ArithmeticDiagram.cuspidal_surface`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CuspidalSurface.lean).
It produces a nonzero analytic joint eigenfunction, a simple algebraic
quotient, and a closed irreducible cyclic subspace of the regular
representation with the prescribed normalized readings. This subspace
lies in the period kernel. Every translated Siegel and Klingen constant
term of the generating section is zero. Its local degree-four spin
polynomials agree with the dual Tate polynomials, and a common rational
Frobenius calculation relates all the places above each rational prime.

The [geometric period proof](CriticalPeriod.md) applies to every
normalized analytic section in the indicated square-integrable
realization over a number field with a real place. The parameter
`realPlace` selects that completion. The quotient carries its Borel
measurable space. No assumptions about constant terms, their
derivatives, chart volume, determinant tests on period matrices or
decay occur in this theorem. The proof derives local compactness and
second countability for the adelic group.

The following inputs still enter the surface theorem.

* A proper geometrically integral group scheme over ℚ, a basis of its
  first p-torsion, a finite exception set and the polarized matrix
  identities for the resulting dual action. The first-level rank and
  the pairing in a symplectic basis still need geometric constructions.
* Arithmetic matrices with separating joint readings at a determining
  family of points and compact-to-face identities on the jets. The
  diagram constructor works from these matrices. Constructing them
  uniformly from an arbitrary surface is unresolved.
* Analytic local frame columns and face rows satisfying transformation,
  separation, stability and Hecke identities, with a common strictly
  lowering height for the shifted operators.
* An open level with finite sheets, a character and a compatible lift,
  invariant quotient measure positive on opens, compact radical orbits
  with invariant probabilities, square-integrable normalized columns
  and finite dimension of the joint Hilbert eigenspace.

These data are significant. In particular a nonzero Hilbert summand in
this result does not construct the global cuspidal GL₄ spin transfer.

## Geometry and arithmetic

`SurfacePoints` takes geometric points as morphisms over Spec ℚ.
The group is commutative by Mathlib's theorem on proper geometrically
integral group schemes. Precomposition by the induced morphism on the
spectrum of the algebraic closure gives the Galois action.

`GeometricDivision` derives surjectivity of multiplication by p from
finiteness of the first kernel. Over the algebraic closure, properness
makes translated power images closed. Jacobson density and realization
of closed points allow comparison with geometric points. The decreasing
closed power images stabilize. At a stable power pⁿ, every point differs
from a p-multiple by a point killed by pⁿ. That kernel is finite by
induction, so finitely many translates of the closed p-image cover the
irreducible variety. One of them is the whole variety. Thus division is
now derived and a preimage can be chosen. This choice is noncomputable.

`TateTower` constructs sequences with x₀ = 0 and p xₙ₊₁ = xₙ.
A p-adic scalar acts on xₙ by its residue modulo pⁿ. The kernel of
evaluation at n is exactly the pⁿ multiples. A sequence with zero
nth coordinate can be divided by shifting it n steps.
`TateBasis` proves spanning from the first coordinate by adic
completeness. It proves independence by dividing a relation repeatedly
by p and using separation. `Surface.FirstLevel.finrank` gives rank four
from the first-level data. `TateDual` and `SurfaceRealization` prove
equivariance under isogenies given reverse maps whose composites act
by multiplication. No prime dividing the degree has to be excluded.

`SurfaceIntegral` compares the inverse transpose of the integral
matrices with the rational dual. A joint finite image is built from
the paired reductions, so both actions use the same group elements.

`GeometricStabilizer` uses finite generation on an affine chart to give
an open stabilizer of each geometric point. `TateContinuity` proves local
constancy of the matrices at every finite precision and continuity of
the resulting rational representation.

`AbsoluteFrobenius`, `SurfaceFrobenius` and `PlaceSystem` construct
geometric Frobenius lifts at maximal ideals using the residue action of
the decomposition group, followed by inversion. The residue cardinality
q is determined by the ideal. The action on prime-power roots of unity
away from p gives the inverse cyclotomic multiplier q. Equality with the
multiplier in the chosen surface basis still requires the polarization
identity. `PlaceIndependence` proves independence of the characteristic
polynomial under the unramified condition. It does not prove good
reduction outside the exception set. `CoefficientEmbedding` supplies
the abstract scalar comparison using cardinality and field structure.
This is not a continuous or computational identification of topologies.

## Finite Galois diagrams and the local spin polynomial

Fix any finite family of Tate threads xᵢ. At level n take the Galois
orbit of the whole tuple (xᵢ,n) rather than the product of the individual
orbits. This remembers which coordinates come from the same element.
`OrbitTower` proves finiteness by compactness and local constancy.
Multiplication by p defines a surjective transition, equivariant under
the absolute Galois group and in particular under every chosen geometric
Frobenius. For a compatible sequence of orbit points, the sets of
elements realizing successive readings are decreasing nonempty closed
sets in the compact Galois group. Their intersection supplies one
element realizing every reading.

`OrbitMatrices` constructs integral permutation actions on successive
levels. If D has entry one exactly when a point projects to the
indicated parent, then D intertwines the two actions, its transpose
intertwines in the reverse direction and DᵀD commutes with the finer
action. D is surjective over ℤ. `JointWords` takes generators from
the joint image of two matrix actions over a Noetherian ring.
Expansion of the identity and each product on those generators supplies
one shared multiplication table after every specialization. This
establishes the unit and multiplication part of a reading for such
paired actions. The finite generation proof uses choice and does not
provide an enumeration algorithm for the absolute Galois group.

For a basis b, `snapshot_iff_dual` proves that the geometric coordinates
of g⁻¹ b at level n agree exactly when the dual matrices of g agree
modulo pⁿ. The inverse is essential. The finite permutation matrix itself
has the wrong space for this comparison. `OrbitSpin` descends the
reading to the orbit and proves uniqueness of the integral characteristic
polynomial from all its reductions. `spin_from_orbit` then identifies its
scalar extension with the spherical degree-four polynomial at each
indexed place using the existing first-level data and polarization.

## Taylor comparison for the actual orbit modules

`KernelAverage`, `KernelDiagram` and `OrbitTaylor` construct the
following realization of the existing arithmetic interfaces. Let T
be the joint finite permutation image at levels n+1 and n. Let N be
the kernel of the coarser action. Write A and S for the fine and
coarse actions, and D for the projection matrix. Over a commutative
ℚ-algebra put

    H = |N|⁻¹ ∑_{k ∈ N} A(k).

Translation of N permutes the summands, so A(k)H = H and H² = H.
Normality gives A(t)H = HA(t). The same average on the coarse side
is the identity, giving DH = D. At each ideal-power jet take D as
both the differential and the face matrix after coefficient change.
The output reads the fine coordinates themselves. The coarse horizontal
action is the identity. The face square follows from DH = D.
`Surface.orbitArrows` supplies these maps for every jet.

If k fixes the coarse stage and moves a fine point j, the functional
y ↦ y(kj)−y(j) is nonzero and kills H. It therefore has eigenvalue zero
for the fine average. The identity on the coarse stage has characteristic
polynomial nonzero at zero. The common multiplication table counts,
with coefficient |N|⁻¹, the elements of N sending one test word to
another by left multiplication. This proves `orbitReading_exists`.
For a Noetherian domain over ℚ the fraction-field inclusion supplies
a determining point for each nonzero element. Applying `finite_return`
to any field specialization onto its target gives a nonzero vector
of fibre sum zero.

Why must an action appear beyond every cutoff? A polarized Frobenius
has determinant q² with q > 1. If the kernels stopped shrinking,
a positive power acting trivially at the cutoff would act trivially
at all later levels, and by surjectivity at all earlier ones. The
snapshot identity and p-adic separation would make that power the
identity on the dual, contradicting its determinant. This proves
`Surface.cofinal_return` with one of the polarized places used in
the surface theorem.

The construction works for the finite orbit modules of any group
scheme in scope with a family of threads. Cofinality uses the
first-level basis and one polarized place. The resulting face is a
geometric fibre sum. An identification with the boundary maps on
the Hilbert–Siegel variety has not been established. Consequently
the orbit theorem does not discharge the automorphic Taylor inputs
of `cuspidal_surface`. In particular, the general construction of
the analytic columns with the specified spherical readings remains
open in this development.

## How the diagram is assembled

`ArithmeticDiagram.build` takes matrices rather than a preassembled
diagram. It uses the middle-column model after cancellation of
contractible pairs. The face square may differ by a term through
the compact differential, because that term vanishes on cycles.
The constructor does not prove the one-degree concentration or the
geometric comparison needed to obtain this model.

At a determining point, the same word multiplication table acts on the
source and singleton columns. The characteristic polynomial of the
singleton action annihilates that action. Its value at the selected
quotient reading is nonzero. This gives the simultaneous separating
coefficients in `Reading.separated`. The commuting horizontal
idempotents remove the unwanted horizontal components without changing
the quotient reading. The existing integral elimination argument then
produces a nonzero output on a finite jet.

For finite free targets, `specialize_kernel` avoids selecting compatible
kernel vectors on all jets. Injectivity on the residue field would give
a left inverse there. Lifting that matrix gives a left composite with
unit determinant on the jet, contradicting the nonzero kernel.
The resulting residue vector can differ from the reduction of the
jet vector. This matters when all entries of the jet vector reduce to
zero.

`GeometricRows` obtains a finite spanning list of actual transformation
defects. A vector annihilating the face rows also annihilates every
defect in their span. The resulting linear combination is a global
analytic section even though its columns need not individually descend.
Strict lowering of the shifted operators selects a joint eigenvector.

## Discrete spectrum and spin

`DiscreteOccurrence.occurs` minimizes the dimension of the intersection
of the selected finite joint eigenspace with a closed invariant
subspace. Orthogonal projections commute with the unitary action.
The cyclic span of the resulting vector is irreducible.
`SphericalOccurrence.spherical_occurs` gives a separate criterion
without a dimension assumption when the spherical equations cover
the entire group. The surface theorem uses the finite-dimensional
criterion.

`CuspOrbits` uses the flags of the plane and line in the standard
symplectic basis. `ConstantTerms.all_periods` proves vanishing on all
translates from the finite period equations and determinant tests.
`DiagramOccurrence` proves that the normalized combination is a
nonzero L² vector and obtains the discrete summand. Local
integrability on each compact orbit follows from continuity.

`PeriodSpan` takes a basis of the span of the actual constant-term
functionals restricted to a finite-dimensional space. Each translated
test can be expanded in that basis, so summing the expansions gives the
Hecke matrices on the tests. `PeriodGeometry` uses this to construct the
alternative in `discrete_surface`. A determinant test on these matrices needs independent
justification since a surviving period necessarily supplies an eigenline.
`PeriodEnergy` separates the squared average and its variance exactly.

`SpinReciprocity` proves det M = q² and the linear coefficient
−q tr M from Mᵀ J M = q J. This determines the full quartic using
only q, the trace and the middle coefficient. `SpinTransfer` rules out
a nontrivial commuting idempotent under full trace-Gram rank and
matching traces. It separately rules out a pair of unit-modulus
roots with ratio a residue cardinality greater than one.

`Surface.descend` constructs a frame and a character trivial on the
normal subgroup. Its square corrects the ratio of the multipliers.
The input includes a candidate second action, a full restricted Gram
matrix, and sample coverage with matching polynomials at all orders.
`ExteriorDescent` proves the six-root Euler identity with the
multiplicity of each character and the effect of the correcting twist.
The pole argument uses a supplied product identity of germs and a
nonremovable singularity.

Constructing a global cuspidal GL₄ transfer, proving the analytic
continuation and pole inputs, producing the automorphic base changes
and descents, and obtaining all-prime local compatibility are still
open in this formalization. The matrix character correction alone
does not construct an automorphic descent.

## Execution

The rational separator uses the project's existing
`Foundations.Spectral.ExactQCharpoly` implementation. Its correctness
is proved in `ExecutableSeparator.lean`. The runtime suite exercises
singleton dimensions zero through six, testing both the killed
coordinates and the outside reading. The proofs over general fields,
geometric points, adic completions and Hilbert spaces use classical
Mathlib foundations and are not all executable.

`Surface.finite_descent` constructs the open normal core from the
ground field and factors the correcting character through its finite
quotient. It proves the order constraint, multiplier correction and
corrected characteristic polynomial equality on the whole Galois group.
The second action and comparison data described under descent still
enter. This descends a Galois comparison. Producing and descending a
cuspidal automorphic representation remains open here.

## A finite test for the character correction

`Surface.finite_twist` removes the all-precision cover and both
polarization forms from the comparison up to finite twist. Fix an
integral comparison action and a full 16-word trace Gram matrix for
the surface on the normal core. A finite list of actual elements of
that core is constructed from the joint integral image. Equality of
the two rational traces on the list is equivalent to existence of one
conjugating frame and a finite character of the quotient correcting
the two representations on the entire absolute Galois group. The
character order divides the index. All corrected characteristic
polynomials agree. Conversely restriction kills the character and
trace is invariant under change of frame.

The list depends on both actions. Its elements have not been proved
to be Frobenius elements, and its trace equalities have not been
proved for an automorphic companion. The theorem does not assume
the existence of a global spin lift as part of the surface data.

## Restricting rational Frobenius simultaneously

`RationalFrobenius` computes the residue degree f from the vector space
of the residue field at w over the field below it. Thus q(w) = q₀ᶠ.
`CommonRationalPlace` selects one geometric Frobenius σ at the
rational prime below a given place. For every w in the fibre it proves

    Frob(w) = (u σᶠ u⁻¹) i

with u carrying the chosen prime above the rational prime to one over
w and i acting trivially on the latter residue field. The construction
works for any lift at w. It uses the action of the full absolute Galois
group on the integral closure and iterates the residue power map.
The same σ works on the whole fibre before any representation is
selected.

`SpinRestriction` shows that the local characteristic polynomial is
the characteristic polynomial of ρ(σ)ᶠρ(u⁻¹iu). If ρ(i) is trivial,
only the power remains. The equality with the correction retained is
unconditional on unramifiedness. `Surface.simultaneous_spin` applies
this to the actual readings at every indexed place.

A family of local spin polynomials does not by itself produce a
cuspidal representation of GL₄. The outstanding global steps include
constructing the spin transfer of the realized representation,
proving its cuspidality, and constructing its automorphic descent
and the holomorphic member over ℚ. The Galois calculation explains
the local data such a descent must match. It does not supply those
global constructions.
