# Matched arithmetic cuts at changing widths

Ravel Project, various models

The largest first layer supplies M. At width k use the quotient at
depth M+k. The principal results are
[changing_width_comparison](../Foundations/NumberTheory/AbelianSurfaces/Scalar/WidthComparison.lean)
and [changing_discrepancy](../Foundations/NumberTheory/AbelianSurfaces/Scalar/MovingStrip.lean).
The earlier [finite-cut comparison](SlowCut.md) explains the Laurent
moment conventions and the [arithmetic exponent](PrimeBalance.md)
identifies the full-frame branch with r = 0.

## One orbit

Choose a compatible tuple of Tate threads with k-th reading vₖ.
Thus pʲ vₖ₊ⱼ = vₖ. Write Qₙ for the ordered-frame quotient projection,
W for the union of its kernels, and xₖ = Q(M+k)(vₖ), where M
is the fixed maximizing depth. The actual canonical backward homomorphism from depth M+k+j
to M+k carries xₖ₊ⱼ to xₖ.

At step i in a window of width k the visible indicator equals 1 exactly
when v at depth k−i lies outside W. This follows by dropping i Tate
levels and applying the first-layer maximum to the remaining torsion.
For the arithmetic first moment F the result is

    F(k+1) − F(k) = 1 if vₖ₊₁ lies outside W, and 0 otherwise.

Once a reading escapes, every subsequent reading escapes because W is
closed under multiplication by p. If full frames fail, choose the
persistent axial point at depth one and lift it to a compatible Tate
tuple. One and the same tuple gives F(k) = k for every k. Under full
frames all these readings vanish in the respective quotients.

## A calculation using Pisot inflation

Let B be the original integer substitution matrix, β its Pisot root,
and L = βB the operation on first moments of closed Laurent chains.
Assume the alphabet has at least three letters and det B is nonzero.
If L had a fixed nonzero vector, then β and 1/β would both occur among
the roots of the characteristic polynomial of B. Removing these two
leaves at least one root, all of modulus strictly less than one. Their
product would have absolute value |det B|, a positive integer. Thus
L−I is invertible. This uses no unimodularity condition.

For the signed strip at width k, each occupied square contributes the
same moment vector v. Its b component is the positive tile length ℓₐ
for the chosen distinct directions a and b. Therefore μₖ = F(k)v.
In the persistent branch the exact two errors are

    L μₖ − μₖ₊₁ = k(L−I)v − v,
    L μₖ₊₁ − μₖ = k(L−I)v + Lv.

Both have a nonzero linear coefficient. The strips themselves are
closed and slow at every width. The length pairing vanishes at each
width and the b component grows linearly in this branch.

## Arbitrary encodings and sublinear errors

Take any sequence of real vectors yₖ of the same finite dimension.
Consider the subspace of linear tests g for which g(yₖ)/k tends to zero.
If every test of the forward or the backward transport error divided
by k tends to zero, precomposition by L−I preserves this subspace.
Indeed, if g(yₖ)/k has any finite limit c, the shifted sequence
g(yₖ₊₁)/k has the same limit. The error estimate then makes
g((L−I)yₖ)/k tend to zero. This works in either direction.

Precomposition by L−I is injective. Its restriction is surjective on
the finite-dimensional subspace. Thus g itself belongs to that subspace,
so c = 0. No bound on unobserved coordinates is used.

Apply this to moments of any sequence of closed Laurent chains, with a
fresh chain allowed at each width. A fixed linear test recovering the
persistent reading with error o(k) would have slope one. Consequently,
in the positive-exponent branch each transport direction must have a
linear test whose normalized error fails to tend to zero. The last
theorem quantifies over all these choices after fixing the one thread.

## Scope

The comparison concerns one inflation per unit increase of width with
one fixed substitution and a fixed linear readout. It does not assume
the transport estimate. For the explicit strips it computes the error
instead. Proving the estimate universally on those strips would require
excluding the positive-exponent branch. The calculation supplies no
actual instance of that branch and proves no impossibility for the
overall arithmetic theorem. Universal geometric return, cuspidal GL₄
spin transfer and automorphic descent remain unproved.
