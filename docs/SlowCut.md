# Slow closed chains and the arithmetic first moment

Ravel Project, various models

This calculation uses the actual Laurent chains and inflation of the
[project's Pisot proof](../Foundations/Substitutions/Dynamics/NoRealTrap.lean)
and the [geometric maps on matched cuts](MatchedCuts.md). The main
declarations are in [ArithmeticLoop](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ArithmeticLoop.lean),
[InflationTransport](../Foundations/NumberTheory/AbelianSurfaces/Scalar/InflationTransport.lean)
and [SlowCut](../Foundations/NumberTheory/AbelianSurfaces/Scalar/SlowCut.lean).

## What the Pisot theorem kills

Write M for the substitution matrix and ℓ for its positive length vector.
For a closed signed chain X the vector μ(X) of first moments satisfies

    ℓ · μ(X) = 0.

The theorem only_length proves that every real linear functional killing
the moments of all slow closed chains is proportional to ℓ. In the proof
it is the choice of a functional in the annihilator that gives zero on
a slow loop. The theorem every_closed_slow then establishes slowness of
every closed chain. Slowness controls the growth of the signed tile count
relative to the Perron power.

## A closed Laurent chain on the actual cut

Take distinct letter directions a and b. At an integer position v use
the path a then b minus the path b then a. Its boundary is zero since
the paths have identical endpoints. Its b moment is ℓₐ and its a moment
is −ℓᵦ, independently of v. In particular even one square disproves the
implication from slowness and closure to vanishing of a transverse moment.
The Lean proof transverse_not_annihilator works for every substitution
in the stated Pisot class with at least two letters.

For the matched width-k arithmetic cut write Tᵢ for the geometric
backward map transported along the inverse match and P = Tₖ. At each
0 ≤ i < k with Tᵢx ≠ Px put a square at i times the a basis vector.
This is an encoding of the actual indicator sequence, not an assertion
that substitution generates the arithmetic orbit.

Let F(x) be the [arithmetic first moment](AxialCollar.md). The endpoint
formula gives F(x) as the sum of the indicators. The theorem cut_strip
applies every_closed_slow to the resulting chain Z and proves together

    bd Z = 0,    Slow Z,    ℓ · μ(Z) = 0,
    μ(Z)ᵦ = ℓₐ F(x),         μ(Z)ₐ = −ℓᵦ F(x).

Thus the exact length pairing cancels for every reading. Dividing the b
component by ℓₐ recovers F(x). These two operations have different
kernels.

## Can another encoding commute with the dynamics?

For every closed chain the original moment_infl formula gives

    μ(inflⱼ X) = βʲ Mʲ μ(X).

The right-hand linear action is injective because β > 1 and det M ≠ 0.
By contrast Tᵢ₊ⱼ = Tᵢ Tⱼ and Tᵢ = P once i ≥ k.

Consider any assignment X(x) of closed chains to points of this cut.
If μ(X(T₁x)) = μ(infl₁ X(x)) for every x, then

    μ(X(x)) = μ(X(Px)).

Indeed the two starting points x and Px have the same image after k
steps. Reflect the moment equality backwards one step at a time by
injectivity. This is moment_factors. No linearity of the assignment
or of a subsequent readout is required.

At Px the arithmetic first moment is zero. In the positive-exponent
branch, longest_cut supplies an x with F(x) = k at every positive
admissible width. Hence in that branch every such assignment either
fails to recover F somewhere or fails the one-step moment identity
somewhere. This is detection_or_transport. For the specific strip the
readout is exact, so strip_step_failure identifies which equality would
fail.

This comparison concerns exact one-step transport on a fixed cut. It
does not prove that positive r occurs. It also does not rule out maps
between changing widths or estimates with controlled boundary terms.
The calculation supplies no contradiction to positive r without an
independent argument about the arithmetic dynamics. Universal return,
global cuspidal GL₄ spin transfer and automorphic descent remain unproved
in this formalization.
