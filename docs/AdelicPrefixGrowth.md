# Arithmetic growth on S-adic prefixes

Ravel Project, various models

The [common-matrix extension](AdelicSadic.md) of Dan Rust’s argument
gives a finite set of places to read Tate data. The resulting comparison
uses the actual equal-letter occurrences of a product substitution.

Fix a common irreducible Pisot matrix M of size n ≥ 2, a prime p dividing
its determinant D, and a starting letter i. Fix an abelian surface in
the project’s geometric setting with its first-level data. Write Qₘ for
projection to the orbit quotient at stage m. A thread x is a tuple of
compatible Tate points. Write x[k] for its depth-k value.

## Reading a matrix residue

[AdelicReadback](../Foundations/NumberTheory/AbelianSurfaces/Scalar/AdelicReadback.lean)
writes D = pR and chooses a p-adic scalar c with Rc = pˢ⁻¹. This choice
works simultaneously for all threads and all stages. At depth l the
row b reads a displacement v by

    ((adj M)^l v)ᵦ · Qₘ((c^l x)[sl]).

Here adj M denotes the adjugate. On M^l times any integer vector the
reading is zero, so it descends to the exact residue group. Multiplying
v by M while increasing l by one preserves the reading. This also
holds on the full inverse limit.

If every row vanishes on every residue at l = nk, the additive order q
of the projected point divides every entry of (adj M)^(nk). Taking
determinants gives qⁿ dividing D^((n−1)nk). Hence q divides D^((n−1)k).
Removing those (n−1)k steps and multiplying by R^k recovers Qₘ(x[k]),
which must therefore vanish. At k = 1 there are finitely many row and
residue pairs. The orbit kernels increase with m. Consequently, if
uniform frames fail, one fixed pair detects a surviving thread for
every m. The converse follows from bounded delay.

## From residues to literal occurrences

[ResiduePlacement](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ResiduePlacement.lean)
uses rational independence of the tile lengths. The length image of
M^l ℤⁿ is dense in ℝ because it is an injective image of ℤⁿ and cannot
be cyclic. In every residue class choose a representative v with
length strictly between zero and the length of i. Uniform coincidence
applies to this entire finite set at once. Thus every sufficiently long
directive block w produces two occurrences of the same letter in the
image of i whose prefix-count difference is exactly M^|w| v. Equality
of physical positions gives this integer equality by carrier exclusion.

## Exact count

[PrefixGrowth](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixGrowth.lean)
reads all equal-letter pairs at precision nk + |w|. Equality of the
tables for two threads forces equality of their projected k-th values.
For each member of the lost subgroup at stages m and m+k, choose one
lifting thread. The theorem `loss_lifts` constructs these choices.
For every such selection, the number of distinct tables is exactly

    p^(r k)

for all sufficiently large m and all blocks of length at least N(k).
The threshold N(k) is independent of m and the lifts. The table entries
can depend on the lifts. The number counts distinct tables for one
representative per subgroup element, without counting extra lifts.

The exponent r is the existing arithmetic loss exponent. Its vanishing
is equivalent to uniform frames. An ordinary coincidence sets the
combined parent and prefix displacement to zero. The prefix difference
alone still reads the parent phase at the increased precision. A proof
that r always vanishes in the scalar-endomorphism case still needs a
restriction on these arithmetic readings.

## One stationary pair for the whole tower

[FixedPrefix](../Foundations/NumberTheory/AbelianSurfaces/Scalar/FixedPrefix.lean)
removes the dependence of the geometric threshold on k. Choose a short
integer vector v with observed length strictly between zero and the length
of the starting tile. From each letter vector subtract the integer part
of its length ratio times v. The resulting vectors and v generate the
whole lattice, and every one gives an overlap. A single application of
uniform coincidence places this finite list in every sufficiently long
block. This step precedes the choice of prime and surface.

At depth k take the integers obtained by reading each generator against
each row of the nk-th power of the adjugate. Choose an entry with least
gcd with the torsion modulus. All these gcds are powers of p, so this
one divides every entry. Generation and the determinant calculation
above show that it divides D^((n−1)k). Bézout gives a decoding multiplier
for the selected entry. Transporting the entry through the matched
prefixes preserves its value at the increased precision.

[StationaryPrefix](../Foundations/NumberTheory/AbelianSurfaces/Scalar/StationaryPrefix.lean)
fixes a block beyond the common threshold. One pair of occurrences and
one row recur at unbounded depths. To read depth k, choose a recurrence
at depth l ≥ k, then multiply by p^(l−k). The row, pair, depths and
multipliers are independent of the surface. The image over all threads
at quotient stage m+k is exactly Qₘ₊ₖ(X[pᵏ]), with X the fourth power
of the geometric point group. Under scalar geometric endomorphisms
this equals the intersection of the kernels of all backward geometric
homomorphisms. Its eventual cardinality is p^(rk). This image equality
removes the choice of representatives in the earlier count.

## What coincidence cancels

[PrefixPrecision](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixPrecision.lean)
keeps the reading depth explicit. For a match after j substitutions the
literal prefix difference is Mʲv. Its residue vanishes through level j.
At precision j+L the adjugate identity gives

    Dᴸ Mʲv = M^(j+L) adj(Mᴸ)v.

Multiplying the input thread by Dᴸ therefore makes all aligned readings
through j+L equal to those of the zero thread. This holds for all rows
and all integer offsets simultaneously. If uniform frames fail, the
persistent thread has projected order pᵏ. Consequently even an arbitrary
function of all these readings that recovers depth k requires pᵏ to
divide Dᴸ. The proof compares indistinguishable inputs directly.

The fixed block and the fixed pair do not bound L. The decoder uses
excess n·l at recurrence depth l. The calculation proves vanishing at
the matched geometric resolution and identifies the additional precision
used to recover an arithmetic reading. It does not exclude positive r.

## Applying the native mass gap

[LatticeMass](../Foundations/NumberTheory/AbelianSurfaces/Scalar/LatticeMass.lean)
constructs a common finite overlap pool from the short generating offsets.
The new packet includes all indexed children for each substitution. Its
offsets lie in the length image of the integer lattice. The lattice
no-trap theorem applies directly, with no assertion of source patch
realizability. To ensure motion, include a lattice offset t strictly
between zero and the shortest tile length divided by β. Such offsets
exist by density. The two first children of the same letter at
separation t overlap at separation βt. Both states are noncoincident,
so the velocity criterion gives a nonzero velocity matrix.

For a family member a write Pₐ for the normalized noncoincident
transition and Hₐ = (I−Pₐ)ᵀ(I−Pₐ). The least eigenvalue Eₐ equals
the native mass gap times the squared information speed. The minimum
E over the finite family is positive. The construction chooses this
number before the prime, surface, orbit stage, and reading depth.
It need not be uniform across different common matrices.

[PrefixMass](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixMass.lean)
uses the decoder row, including its integer multiplier. For a block
of length j, evaluate the reading at Mʲv, with j extra residue levels.
The theorem `prefixRow_transport` identifies this additive map on v
with the original row at its original precision. In particular it reads
the actual matched prefix difference at the chosen parent offset.

On each noncoincident state set f to one when this row is nonzero at
its offset and to zero otherwise. If the decoded value is nonzero,
some generating offset has nonzero reading, so ‖f‖² ≥ 1. Therefore

    ‖f − Pₐ f‖² = ⟨f,Hₐ f⟩ ≥ Eₐ ‖f‖² ≥ E.

The theorem `stationary_mass_cost` sums this estimate over one lift of
each member of the lost subgroup at stages m and m+k. At every
sufficiently late m, it gives

    Σₓ ‖fₓ − Pₐ fₓ‖² ≥ (p^(rk) − 1) E.

The sum counts separate evaluations. Two different lifted members may
give the same binary indicator. No orthogonality or disjointness of
these indicators enters the proof.

The theorem `fixed_signal_iff_zero` characterizes the equality Pₐ f = f
for these indicators. It holds exactly when the additive reading
vanishes on the whole lattice. The refinement identity transports a
parent along Mʲ with increased precision. Pₐ averages the actual child
offsets, which include the prefix differences, and removes coincidences.
The theorem `live_reading_not_fixed` proves that every nonzero decoded
reading fails this second invariance. Thus the mass gap quantifies the
cost of the distinction. Excluding positive r by this estimate would
require independent control of that cost across the arithmetic classes.

## The aggregate at the arithmetic level

[PrefixDistribution](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixDistribution.lean)
strengthens the stationary decoder. The selected adjugate entry generates
the ideal of all entries modulo the torsion modulus. Indeed its gcd with
that modulus is a power of p dividing every other entry. The same
Bézout calculation that recovers the projected point therefore gives
integers hₖ(v) for **all** lattice offsets v. At depth k, the normalized
row on v reads hₖ(v) times the recovered class x. This identity holds
before taking indicators. The coefficients do not depend on the surface
or on the choice of a thread representing x.

[LossOrders](../Foundations/NumberTheory/AbelianSurfaces/Scalar/LossOrders.lean)
computes the entire order filtration. In the stable range, multiplication
by pᵗ maps the lost group at (m,k) onto the lost group at (m+t,k−t).
Lifting a torsion tuple to a thread proves surjectivity. The kernel
has cardinality p^(rt). Consequently, for 1 ≤ t ≤ k, exactly

    p^(rt) − p^(r(t−1))

classes have order pᵗ. Every such class gives the same signal fₜ,
equal to one at offset v exactly when pᵗ does not divide hₖ(v).

[JointPrefixGap](../Foundations/NumberTheory/AbelianSurfaces/Scalar/JointPrefixGap.lean)
uses this count to calculate the raw sum. With P the noncoincident
transition, J the number of its states, and E₀ the ground energy,

    Eₖ = Σ_{t=1}^k (p^(rt) − p^(r(t−1))) ‖(I−P)fₜ‖²,
    (p^(rk)−1) E₀ ≤ Eₖ ≤ (p^(rk)−1) J.

For the upper bound each component of fₜ and P fₜ is in [0,1].
The count incorporates repeated evaluations. The normalized sum stays
bounded even in the positive-exponent branch.

## Following a reading through the full sweep

[PrefixLift](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrefixLift.lean)
keeps a second lattice variable z. For an indexed edge from offset v
to v′, write δ for the plus prefix minus the minus prefix. The actual
edge law gives v′ + δ = Mv. Updating z to Mz + δ therefore sends
v + z to M(v + z). All indexed edges with the same source and target
give the same δ.

The full transfer takes the child-mass average of the corrected
readings, including coincidence exits. On functions g(v+z) its action
after j substitutions is exactly g(Mʲ(v+z)), for any directive block.
With the arithmetic precision increased by j, the lifted phase then
reads the original value. At a coincidence v′ = 0 and δ = Mv, so the
correction retains the entire inflated offset.

For a repeated family member, write Sⱼ(i) for the probability of
surviving j steps without coincidence from i. The corrected transfer
restricted to the surviving histories gives exactly

    Sⱼ(i) g(Mʲ(vᵢ+z)).

The full contribution minus this term is the sum of first-entry weights
Sₜ(i) − Sₜ₊₁(i) for t < j, each times the same corrected final reading.
This identity uses the actual occurrence weights.

The theorem `lifted_summability` counts every arithmetic class. Pick a
block with maximum survival q₀ < 1 and repeat it enough times to get a
block of length D with maximum survival q satisfying p¹⁵ q² < 1.
Since r ≤ 15, after Dk steps the total energy of the surviving readings
is at most J(p¹⁵ q²)ᵏ for arbitrary [0,1]-valued terminal readings.
The series over k converges. The block length can depend on the prime
and the packet. It is independent of the lifting threads and k.

The exact first-entry formula explains why this summable quantity and
the raw energy Eₖ have different growth laws. The arithmetic reading
retained at a coincident exit contributes to the full sweep. It is
outside the surviving histories to which the native spectral gap applies.
A universal conclusion about r still requires an arithmetic argument
controlling that contribution.

[The lifted linear carrier principle](LiftedLCP.md) identifies the module of compatible first-exit readings and proves its rank equals the loss exponent.
