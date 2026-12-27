# Vanishing at the critical exponent for scalar weight two

**Ravel Project, various models**

This is the period argument formalized in
[`Cusp.analytic_cuspidal`](../Foundations/NumberTheory/AbelianSurfaces/Scalar/AnalyticCuspidality.lean).
It starts with a square-integrable normalized analytic section. The proof
uses the real-place weight law and the exact growth of a translated chart.
The same argument treats both parabolics.

## Statement and conventions

Let F be a totally real number field, G the adelic symplectic similitude
group of genus two, Z its adelic center and Γ its rational points GSp₄(F).
Use the invariant Borel measure on ΓZ∖G, positive on open sets. Let f be an
analytic section as in `BettiAnalytic`, at an open finite level. Write
Φ(g) = f(g)/η(g) for the normalized adelic reading, where η is a continuous
character. Suppose Φ descends to this quotient and is square integrable.
For either the standard Siegel or the standard Klingen unipotent radical U,
use the compact quotient U(F)∖U(𝔸) with invariant probability measure.

**Theorem.** For every h, the constant term P(h) = ∫ Φ(uh) du vanishes,
for each of the two radicals. In the Lean convention the point represented
by h is the right coset of h⁻¹, and P(h) is the constant term at h⁻¹.
Consequently the hypothesis of the period-kernel implication in
`ArithmeticDiagram.discrete_surface` holds in this realization.

We use only one real place. All matrices below act there and are the
identity elsewhere unless they denote infinitesimal actions. The proof
also works over a field with a real place in this frame model. We use
the ordinary locally compact adelic topology and Borel measures.
The Borel convention on the central quotient is explicit in the theorem.
The topology of the adelic group is derived in Lean.

## 1. Weight on the expanding direction

Take the order e₁,e₂,f₁,f₂. Let E = diag(1,0) and set

    a(t) = diag(t,1,1/t,1),     H = diag(E,−E),     t > 0.
    N(T) = [ 0  T ]             W = h [ iI ] = [ X ].
           [ 0  0 ]                   [  I ]   [ Y ]

Here h in the frame formula means its real matrix. With J having upper
right block −I and lower left block I, we have WᵀJW = 0 and
W*JW = 2i ν(h) I. If Y kills a vector then the latter identity evaluated
on that vector forces it to be zero. Thus Y is invertible and Z₀ = XY⁻¹
is symmetric by the first identity.

The character η is trivial on the symplectic paths used here. Indeed an
upper symmetric shear is conjugate to its square by a symplectic scalar
block dilation, so its character is one. The same holds for lower shears.
A positive diagonal symplectic dilation is conjugate to its inverse and is
a square of another such dilation. The elementary shears of the Levi GL₂
are likewise conjugate to their squares by a diagonal Levi element.
Consequently η is trivial near the identity in Sp₄. To see this, factor
a matrix with top left block A near I as a lower symmetric shear, a
diagonal block (A,A⁻ᵀ), and an upper symmetric shear by block elimination.
The shear parameters CA⁻¹ and A⁻¹B are symmetric by the symplectic
identities. Ordinary elimination of A uses elementary shears and positive
diagonal entries. This proves the assertion on each required short path.

The key identity is

    H W = N(E Z₀ + Z₀ E) W + W D,     D = −Y⁻¹ E Y,     tr D = −1.

Multiplication gives the lower block −EY. The extra upper term Z₀EY
cancels against XD. The translation matrix is a linear combination of
E and the symmetric off-diagonal matrix with entries 1. Both real
translations belong to both radicals, as one sees by applying the two
gradings in `CuspOrbits`. In particular no translation in the second
diagonal direction is needed.

For the derivative of Φ(u a(exp s) h) at s = 0, multiply the displayed
frame identity on the left by u. Its scalar coefficients are independent
of u. In the translation terms the varying factor is on the **right of u**.
Right invariance of the radical probability therefore kills the integrals
of the two real derivatives. The extension to complex coefficients follows
from the complex differential of the local analytic reading with fixed
similitude. For the vertical term first take D skew-Hermitian. The
corresponding right compact path acts on the frame by exp(sD). Indeed
a unitary matrix A+iB acts via the real block matrix with rows
(A,−B) and (B,A). The section law contributes det(exp(sD))⁻², hence
derivative −2 tr(D) times the original value. Every complex matrix is a
complex linear combination of skew-Hermitian matrices, by splitting it
into its Hermitian and skew-Hermitian parts. This proves the same
differential formula for the D above. Only the differential has been
extended. No arbitrary complex change of frame is asserted to lie in
the real orbit.

These differentiations under the integral are local. On a compact
interval of s the radical quotient has a finite cover by relatively
compact local lifts, since U(F) is discrete. On each lift finite parts
are locally constant for the section by the open level, and the
normalizer is continuous and constant in the symplectic path direction.
A finite cover by analytic charts bounds the differentiated integrands
uniformly. Equivalently one can integrate the differential on the
tangent subspace spanned by the indicated variations. Its complex
linearity there follows on each chart, independent of choices because
the real path derivatives agree. A linear extension to the full frame
space can be made by completing a basis.

Repeat at a(exp s)h. The resulting equation and its integral are

    d/ds P(a(exp s) h) = 2 P(a(exp s) h),     P(a(t) h) = t² P(h).

The coefficient 2 comes from weight two on a rank-one dilation.
`PeriodTangent` and `PeriodScale` verify the frame split, trace, derivative
calculation from the linear differential identities, and integration.

## 2. An explicit chart of positive volume

Here we switch to the Lean convention X = G/(ΓZ) with left action.
Keep the original coordinate order. The first real expanding group has
the following entries.

    U(x,y,z) = [ 1  −y   z   x ]
               [ 0   1   x   0 ]
               [ 0   0   1   0 ]
               [ 0   0   y   1 ]

The last entry in the product coordinates is z+c−ya+xb for the product
U(x,y,z)U(a,b,c). The other two entries add. Direct matrix multiplication
proves symplecticity. Conjugation by a(t) acts by (tx,ty,t²z).
Write V = JUJ⁻¹ for the opposite group. Conjugation contracts its
coordinates by the reciprocal factors. Write Zₐ for the common centralizer
of the dilations and choose a compact neighborhood S of the identity in G.
Let B consist of the products U V k, with both triples in [−1,1]³
and k in S ∩ Zₐ. All these factors range in compact sets.

Why does B have interior? Let M denote the matrix of a nearby group
element at the distinguished real place. In its f₁ column divide the
e₂, f₂, e₁ entries by the f₁ entry, in that order, to get (x,y,z).
Left multiplication by U(x,y,z)⁻¹ reduces this column to a multiple
of f₁. Call the resulting matrix M₁. In its e₁ column divide the
negated f₂ entry, the e₂ entry and the negated f₁ entry by the e₁ entry.
These are the three coordinates of the V factor. Removing it preserves
the reduced f₁ column and reduces the e₁ column to a multiple of e₁.
The symplectic similitude equation now forces the corresponding
off-diagonal row entries to vanish. The residual matrix commutes with
every dilation. All other places commute automatically because the
dilation there is one. At the identity both pivots are one, both triples
are zero and the residual is the identity. Continuity gives membership
in B throughout a neighborhood. Thus B has positive right Haar volume.

The Lean files `RootElimination`, `RealCoordinates` and `ChartInterior`
implement this elimination and prove the neighborhood assertion.
There is no implicit lower bound on volume as the level varies.

## 3. Uniform comparison on the quotient

Let λ be right Haar measure, obtained by inversion from left Haar
measure. Write m for the invariant quotient measure. If the section
is zero there is nothing to prove. Otherwise some positive level set
of its squared modulus is a nonempty open set of finite measure.
Transitivity and invariance give local finiteness everywhere.

Fix a compact set K in G and a compact set of points x in X, here
the image of one of the two radical orbits. The quotient map is open,
so a finite subcover by projections of relatively compact neighborhoods
gives a compact set R of representatives for these points. Let Ω be
the projection of the interior of a compact identity neighborhood W.
Its measure is positive and finite. For each y in Ω and each x under
consideration, some h in RW⁻¹ satisfies hy = x. For a Borel set E let
T be the set of k in K with kx in E. Then Th is contained in the set of
g in L = KRW⁻¹ with gy in E. Its right Haar volume equals λ(T).
Integrating first over Ω and then reversing the order of integration gives

    λ(T) m(Ω) ≤ ∫_L ∫_X 1_E(gy) dm(y) dλ(g) = λ(L) m(E).

This proves a uniform bound on K. It requires no measurable selection
of the representatives. The proofs are `patch_fubini` and `uniform_volume`.

For an integer t ≥ 1, the set a(t) B a(t)⁻¹ is covered by at most
63t⁴ left translates of B. The two contracted coordinates and the
contracted central coordinate remain inside their boxes. In the
expanding factor write a = floor x, b = floor y and
c = floor(z+bx−ay). After left division by U(a,b,c), all three
coordinates belong to [0,1). The third rounding includes the cross
term. Since |z+bx−ay| ≤ 3t² the number of centers is bounded by

    (2t+1)² (6t²+1) ≤ 63t⁴.

To estimate the pushforward of B under b ↦ b a(t)⁻¹ x, translate
these cells by a(t)⁻¹ on the left. Left translations on right Haar
measure introduce a modular character. It is one on a(t) by conjugacy
to the inverse and taking a square root. It is one on each U(x,y,z)
because conjugating U(x,y,z/3) by a(2) gives U(x,y,z)U(x,y,z/3).
Thus the chart translations preserve λ. Apply the fixed comparison
to each cell, using invariance of m to translate the target set E.
After normalizing the volume on B to probability the result is

    ∫_B H(b a(t)⁻¹ x) db ≤ C t⁴ ∫_X H dm

for every nonnegative Borel H. The constant is uniform in t and x.
`HaarShift` proves exactly the two modular identities needed here.
`AdelicVolume` derives the bound on the actual quotient.

## 4. The critical exponent

The squared modulus of the period grows by t⁴. Applying the comparison
to the entire squared modulus would cancel the two powers and give
no decay. Instead use Hₖ = max(|Φ|² − k,0), in quotient coordinates.
The orbit variance identity bounds the squared average by the average
of the squared modulus. Integrating over the chart gives

    t⁴ ∫_B |P|² db ≤ k + C t⁴ ∫_X Hₖ dm.

First divide by t⁴ and let the integer t go to infinity. Then let k
increase. The last integral tends to zero by domination by |Φ|².
Consequently the continuous period vanishes on the support of
normalized chart volume. To reach any g choose one point b₀ in that
nonempty support and translate the observable by g b₀⁻¹. Invariance of
m preserves its square integrability. The same scaling equation holds
at every translated base point, so evaluating at b₀ gives zero at g.
This avoids any claim that the chart boundary has measure zero.

## 5. From the analytic section to the discrete summand

`SectionDifferential` differentiates the analytic germ on the leaf
of fixed multiplier. `UnitaryLift` realizes the complex unitary matrix
as a real symplectic block at one completion. `CompactWeight`
differentiates the determinant on the exponential of every skew-Hermitian
direction. `SectionJet` obtains the three left derivatives and the
vertical identities from one complex linear functional. The minus signs
on the shear derivatives in `AnalyticOrbit` arise from the inversion
convention. `PathRegularity` and `OrbitRegularity` give continuous
dependence on the orbit parameter using local constancy at open
finite level and the quotient topology. `AnalyticScale` integrates
these identities. No jet or derivative is supplied by the caller.

`FiniteLocal` proves compactness of each finite-place integer ring by
approximating residue classes with global integers. `AdeleTopology`
covers the restricted product by countably many principal charts.
`GroupTopology` passes to the closed similitude group. Thus the Haar
calculation uses the topology constructed from the number field.

Finally `ArithmeticDiagram.cuspidal_surface` applies vanishing to the
normalized section already produced by the arithmetic comparison and
places the irreducible cyclic summand in the period kernel. See
[the surface theorem and its scope](SurfaceOccurrence.md) for the
arithmetic inputs and the distinction from global spin transfer.
