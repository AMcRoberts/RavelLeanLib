# Betti cochains, adelization and the scalar return

**Ravel Project, various models**

See [surface arithmetic and discrete occurrence](SurfaceOccurrence.md)
and the [geometric period argument](CriticalPeriod.md) for the subsequent steps.

The public import is `Foundations.NumberTheory.AbelianSurfaces.Scalar`.
The source is the [December 11 draft of *Modularity of abelian surfaces over Q*](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces).
The constructions below address the scalar branch. The draft is a guide
to the arguments and supplies no Lean axiom.

## Where to start

| Declaration in the Scalar namespace | Output |
| --- | --- |
| `Betti.arithmeticComplex`, `Betti.middleBetti` | Equivariant singular cochains and cohomology in degree 3 times the field degree |
| `Betti.pull_bijective`, `Betti.pull_face` | Scalar cochain comparison at covering levels, compatible with every face |
| `Betti.hecke` | Unaveraged Hecke operator on middle cohomology |
| `Betti.realize_zero`, `Betti.realize_hecke` | Persistence of classes in the smooth tower and transport of Hecke eigenrelations modulo boundaries |
| `Betti.betti_constituent` | A simultaneous simple smooth quotient from a nonzero class |
| `Betti.analytic_return` | A nonzero analytic weight-two frame section and a simple algebraic quotient from the Taylor data |
| `Betti.common_spherical` | Intertwining coefficient functions agreeing on the double cosets with shared eigenvalues |
| `Boundary.table_exclusion` | An explicit finite-quotient test excluding the two possible Levi readings |
| `Betti.good_spin`, `Betti.unitary_spin` | Exact comparison with the library's Euler polynomial and its unitary rescaling |

## Geometric model

For a number field F the group is represented by pairs of an invertible
four-by-four matrix and a unit satisfying the symplectic similitude
identity. The archimedean and finite groups are formed over the actual
infinite and finite adele rings of F. The two rational actions come from
base change. The archimedean quotient is by the centralizer of the
standard complex structure. The intended application is totally real.

Write X for this homogeneous space and B for the group of points
over the finite adele ring.
At level K the cochains take a continuous simplex in X and a label in B.
They are right K-invariant and transform by the coefficient representation
under the diagonal rational action. Precomposition by simplex maps gives
a cosimplicial module. Mathlib's alternating coface complex supplies its
differential. The cochain construction works in all degrees.

For trivial coefficients the orbit space is the rational quotient of
X × B/K. At an open level for which the orbit projection is a covering
map, a singular simplex lifts by contractibility and local path
connectedness. Its finite label is constant by discreteness. Two lifts
differ by one rational translate and a level change, by uniqueness of
lifts from one vertex. This proves the cochain comparison. The covering
map property is an explicit geometric premise in this result.

The coset space for t is K modulo the subgroup of k such that
t⁻¹kt belongs to K. Compactness and openness give finiteness. Summing
the right translates over these cosets preserves both equivariances and
commutes with face restrictions. No averaging factor enters this operator.

## From fixed level to a smooth constituent

In characteristic zero a primitive that appears only after refinement
can be averaged over its finite orbit under K. The resulting primitive
is defined at the original level. This proves the exact zero criterion
for a cocycle in the smooth tower. The construction uses all open
stabilizers and does not require a chosen chain of normal subgroups.

For a surviving class take the left ideal of relations of the group
algebra acting on it. Any maximal left ideal containing it gives a simple
quotient where the identity class is nonzero. Each Hecke relation holds
on that same vector. This is an existence proof using classical choice.
The finite-place action is smooth. Neither this argument nor evaluation
of a cocycle on a simplex identifies the quotient with a discrete
automorphic representation. Evaluations themselves depend on the
cochain representative.

## The archimedean factor and global functions

In the standard frame with blocks (iI,I), a stabilizer element acts on
the two columns by its bottom block Ci+D. The frame law used for a
right change of basis is the product over infinite places of
ν³/det(Ci+D)². Thus a scalar r acts by r². This fixes the inverse
determinant convention for this frame. The normalized local reading
admits a complex analytic extension near the frame. The condition is
stable under the actual finite coset sums.

The primary subspace is constructed by successive inverse images of
zero under the shifted Hecke operators. Membership means that every
word of some common length kills the vector. Acting by one nonzero
shift lowers that length, so a nonzero vector in a stable kernel gives
a simultaneous eigenvector there. The proof permits an infinite set
of tests. It assumes neither commutativity on unrelated summands nor
an eigenbasis.

In `analytic_return` the earlier arithmetic elimination, diagram
specialization and coefficient descent produce the starting vector.
The layer maps now have the analytic primary as their coefficient
space. Constructing those maps for a surface is a substantive input.
The output is a nonzero rationally invariant adelic function, its
specified Hecke relations and a simple quotient of the algebraic
right translates. Local frame analyticity does not by itself establish
extension over a toroidal compactification or square integrability.

The comparison `common_spherical` treats the two actions together.
Normalize a linear functional at each vector and average it over K
with probability Haar measure. The integrands are locally constant.
The resulting linear coefficient maps intertwine right translation.
When both vectors have the same eigenvalue c on a double coset with
d sheets, both normalized coefficients are c/d there. The proof does
not assume that all of the eigenvalues agree.

## Boundary and spin calculations

For a positive exponent N the executable search selects a prime q
larger than 3 and N, an auxiliary prime ℓ above a supplied bound with
q dividing ℓ−1, and a root of exact order q modulo ℓ. Termination uses
Mathlib's prime progression theorem and the order theorem for finite
groups. No distribution theorem for surface Frobenius elements is
assumed as an axiom.

The diagonal element with roots z, z² and their inverses is obtained
as one commutator using the standard symplectic matrix J. This kills
all abelian readings. Four distinct roots force any matrix with this
power to be diagonal in the same basis. A nondual plane pair cannot
become dual after powering because its complementary root is also
present and distinct eigenlines cannot acquire the same powered root.
This allows the executable power-sample tables to be used. The
conclusion requires the stated residual image and table coverage.
Applying it to a geometric boundary also requires proving that nonzero
restriction yields the specified Levi identities.

The spin calculation uses the normalization in `ncs:native-classical`.
The full and normalized quartics differ by rescaling the variable by
the central reading and dividing by its fourth power. For a good Euler
factor with trace t and middle coefficient m, the three readings are
q⁻², t and (m−(q³+q)q⁻²)/q. The code performs this computation over a
field. The unitary identity uses an exact square root of q.

## Remaining work for the manuscript's main theorem

The equivariant complex and the Hecke action are defined independently
of any abelian surface. A proof for an arbitrary surface still needs
its localized Betti classes, the arithmetic donor family and its Taylor
diagrams, and their comparison with the proper analytic sections.
The construction here does not prove the residual image and Frobenius
coverage for that family, derive the Levi condition from toroidal
restriction, or realize the simple algebraic quotient in the
holomorphic cuspidal discrete spectrum. Cuspidal spin transfer,
solvable descent and compatibility at all primes remain further steps.
