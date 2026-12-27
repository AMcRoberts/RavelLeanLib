# From torsion orbits to Betti classes and the packet test

**Ravel Project, various models**

The source is the [December 11 manuscript on modularity of abelian surfaces](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces).
The relevant parts are the public inputs to packet classification, the
proof of `prop:classical-section-spin` and the following proposition
`prop:scalar-two-solvable-descent`. In the local TeX file the transfer
argument begins at line 13946. The orbit realization and companion
calculation below are project constructions. The paper uses global packet
classification for the transfer.

## What is realized

For a proper geometrically integral group scheme over ℚ with a full
four-element integral Tate basis, let Xₙ be the orbit of the ordered
basis modulo pⁿ. The basis can come from the project's first-level
construction. For the cofinal nonvanishing results we also use a
polarized Frobenius at a single place away from p.

The Lean theorem [`Deck.orbit_betti`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/OrbitCohomology.lean)
constructs, past any prescribed level N, an n ≥ N and an explicit
normalized difference y of two markings in Xₙ₊₁ in one fibre over Xₙ.
The projection D and the coarse kernel average H both kill y. Reading
y in degree-zero GL₄ Betti cohomology gives a class whose restriction
to GSp₄ cohomology is nonzero. The character of this line is constructed
in the proof.

In every positive degree, one and the same y gives a split return on
the earlier congruence-fixed part of the smooth GL₄ cohomology tower.
[`Deck.symplectic_return`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/SymplecticReturn.lean)
constructs such pairs on the symplectic side as well. The latter theorem
quantifies over the coefficient representation and the degree. Its degree
parameter d refers to cohomology in degree d+1. In particular, d = 2
gives the rational Siegel middle degree. These are operator identities
on the old space. They do not assert that a specified eigenspace in it
is nonzero.

### Congruence levels and projection

The integral dual matrices are inserted at p with identity at all other
finite places. Equality on one full marking is equivalent to equality of
the matrices modulo pⁿ, hence to equality of permutations of Xₙ.
The intersection of the kernels is the kernel of the resulting adelic
action. Compactness of the absolute Galois group shows that the preimage
of any identity neighborhood contains one of the finite kernels.
Smoothness then puts each cohomology class in some finite level.

For a target representation M the equivariant families u on Xₙ are
identified with fixed vectors by evaluation at the initial marking.
Their linear readings are

    send(u,y) = Σᵢ yᵢ u(i).

They intertwine the actual finite permutations with translations in
M. Pullback of u is adjoint to the orbit projection D for this pairing.
The matrix H from the Taylor diagram induces an idempotent on families,
whose image is exactly pullback from the previous level.
`Deck.survives_iff` says that a family detects some y killed by D and H
precisely when its base vector fails to descend.

The algebraic inclusion GSp₄ → GL₄ acts contravariantly on equivariant
cochains by restricting the finite label and composing the simplex with
the map of symmetric domains. The argument works for each simplex map,
hence for the alternating differential and on homology. At a polarized
Frobenius, the adelic similitude has the same standard matrix as the GL₄
translation. A general Galois matrix is not assumed symplectic. On the
GSp₄ side `symValue` uses the markings admitting a symplectic lift.
Independence of that lift follows from the level condition.

### Why the two markings give an exact return

A power of the chosen Frobenius acts trivially at the prescribed old
level. Its p-adic determinant still has square different from one, by
the determinant q² of the original Frobenius. An everywhere integral
rational idele with integral inverse is a global sign. Thus a small
enough open subgroup testing the square at p separates that power
from the rational ideles. A character of the discrete abelian quotient
with values in ℚ/ℤ detects it. Exponentiation gives a unitary character,
which we pull back by determinant.

Take the first transition at which this character is detected. There
is an element h fixing the coarse level whose character a is different
from one, and the character is trivial on the next kernel. With i the
initial marking, use

    y = (δ(h i) − δ(i)) / (a − 1).

Averaging over the coarse kernel identifies the two point masses.
On a character eigenvector their difference instead multiplies by
a − 1. This gives the exact recovery. In degree zero the cochain is
the character of the finite label and is constant on each simplex.
The proof uses the actual cycle-to-homology isomorphism in degree zero.
In positive degrees multiplication by the character commutes with the
differential and carries smooth boundaries to smooth boundaries.
Twisting, evaluating y, and untwisting recovers the old class.

The twist changes a sum of right translates with common character a
and eigenvalue c to one with eigenvalue ac. In degree zero the
unaveraged double-coset eigenvalue is the number of sheets times the
character at the representative. This calculation is the reason that
nonvanishing here alone does not give the desired spin spectrum.

## Constructing and recovering the spectral data

[`Foundations.CompanionCharpoly`](../Foundations/CompanionCharpoly.lean)
now proves the companion determinant over a commutative ring in
`RingModel`. The integer interface remains available. The local
rank-four polynomial P supplies the same companion, with both axes
reversed. The first four row iterates of the initial coordinate are
the identity matrix. For exponent tuple n, take the determinant of
the four rows with these iterate numbers. Its value at (0,1,2,3)
is one. Repeated exponents give zero.

Multilinearity of the determinant of the row matrix times tI−C gives
all four elementary shift equations. The r-th operator increments
each subset of r exponents and sums. Its eigenvalue is (−1)ʳ times
the coefficient of degree 4−r in P. This polynomial argument also
works with repeated roots. Taking a product on finitely supported
exponent profiles gives a simultaneous normalized solution across
all the indexed places. It is constructed over ℤₚ, and specialization
modulo pⁿ gives exactly the solution computed from the geometric
snapshots at level n. The complex realization uses the same coefficient
embedding as the original readings.

The solution on weakly increasing offsets is unique given its four
shift equations, origin value and zero on attempted wall crossings.
Subtract one from every positive offset at a selected place. Restoring
the occupied coordinates is the unique move of maximal weighted height
among moves of that size, with weight i+1 at coordinate i. All other
moves have lower height or hit a collision. This gives local induction
and then induction on the finite support of a global profile.

[`Surface.readings_recovered`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/SpectralReadback.lean)
recovers trace and middle coefficient by the first two operators at the
origin. The original central normalization q⁻² completes the three
GSp₄ tests. [`ArithmeticDiagram.cuspidal_spectrum`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CuspidalSpectrum.lean)
uses precisely the previous surface comparison inputs and expresses the
returned section's Hecke eigenvalues and the discrete constituent's
readings through this function. The shift equations are polynomial
equations. Identification with global GL₄ automorphic functions would
require a further theorem.

## The actual global argument in the manuscript

The paper uses Gee–Taïbi's six-type classification. In types (c)–(f)
a pair of unitary spin roots would have ratio q. Purity rules this out.
Type (b) requires two degree-two blocks. The paper obtains Galois
representations for these blocks using Barnet-Lamb, Gee, Geraghty and
Taylor. Chebotarev and Faltings exclude the resulting split system.
Type (a) gives the cuspidal transfer. The next proposition uses cyclic
base change and descent of Arthur–Clozel, an exterior-square pole,
Hundley–Sayag, a holomorphic packet selection and the Galois comparison
of Mok. These references explain the route. They supply no Lean axioms.

The new [packet calculation](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PacketDensity.lean)
derives full matrix span from semisimplicity and a scalar commutant
using Jacobson density. Select sixteen elements giving an invertible
trace Gram matrix. Their products distinguish the representation from
every direct sum of two two-dimensional representations. Indeed the
projection onto the first summand commutes with the split image.
Equal trace products would make its Gram matrix invertible too, so
its commutant would be scalar, contradicting that projection. The
same sixteen tests survive coefficient extension. In every coset
one translated test has nonzero trace by nondegeneracy. This detects
every nontrivial twist trivial on the testing subgroup.

[`Surface.split_packet_trace`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/SurfacePackets.lean)
specializes this to the surface. For any proposed continuous pair of
degree-two actions it proves a disjunction. Either semisimplicity
fails, a nonscalar endomorphism exists, a good trace disagrees, or a
nonempty conjugation-invariant open set of discrepancies is missed by
the indexed Frobenius elements. The subsequent
[good-prime argument](PrimeCoverage.md) eliminates the omission
alternative when comparing full characteristic polynomials and gives
explicit residual tests for the split, descent and twist steps.

## Scope

The construction gives a genuine orbit action, a nonzero component
class, a split operation on existing cohomology, and exact radial
spectral data. The remaining task is to produce the required arithmetic
cohomology and analytic comparison for a general surface and establish
the global packet and descent results. Neither a determinant character
nor a solution of the radial equations establishes the cuspidal GL₄
occurrence needed in the paper.
