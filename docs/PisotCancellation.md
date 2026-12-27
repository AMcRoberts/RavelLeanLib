# Applying Pisot cancellation to the arithmetic strips

Ravel Project, various models

The reference proofs are
[NoRealTrap.only_length and no_real_trap](../Foundations/Substitutions/Dynamics/NoRealTrap.lean),
[RecurrentLoops.loop_area](../Foundations/Substitutions/Dynamics/RecurrentLoops.lean)
and [SlowSpan.all_slow_of_annihilator](../Foundations/Substitutions/Dynamics/SlowSpan.lean).
The arithmetic notation follows [ChangingWidths](ChangingWidths.md).

## What cancels in Pisot

In only_length, the test functional is chosen from the annihilator of the
moments of slow closed chains. Subtraction of its length component makes
the functional bounded on the relevant tile positions. For a closed chain
the subtraction leaves the moment pairing unchanged, since the length
functional already gives zero. Slowness survives inflation. The chosen
functional therefore pairs to zero on each inflated loop. This identity
is used in loop_area before bounding the two end pieces. The finite
cyclic tests and the collar estimate then force the adjusted functional
to vanish. Duality yields sufficient independent slow moments to deduce
slowness of every closed chain.

The final contradiction uses a second argument. A realized trap supplies
a return word y and a source word W. The difference between the paths
Wy and yW is a fixed closed chain. The trap forces a positive fraction
of the expanded interval to survive in its signed count. That contradicts
slowness of this very chain.

## Apply the annihilator calculation to the error itself

Let μ denote the moment, L = βM the real moment operator, and D = L−I.
For nonsingular Pisot M of dimension at least three, D is invertible.
[ErrorAnnihilator](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ErrorAnnihilator.lean)
applies the original only_length theorem to the test f composed with D.
If f kills all inflation differences of slow closed chains then

    f D = c ℓ,                 ℓ D = (β²−1) ℓ.

Surjectivity of D gives f = c ℓ/(β²−1). The converse follows from
closedness. This determines the entire annihilator of the linear error.

One base letter a suffices. With v_ab the moment of the oriented unit
square in directions a,b, every closed X satisfies

    ℓₐ μ(X) = Σ_b μ(X)ᵦ v_ab.

[StripAnnihilator](../Foundations/NumberTheory/AbelianSurfaces/Scalar/StripAnnihilator.lean)
proves this identity and applies it to the error directions Dv_ab.
For the actual strips, [arithmetic_cancellation](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PisotCancellation.lean)
proves that a test has bounded error along arbitrarily large widths
for every thread and every b distinct from a exactly when full frames
hold or the test is proportional to length. Bounds may depend on the
thread and b. Subtracting a multiple of length at any width leaves the
error exactly unchanged.

## A single strip and all cyclic probes

[CyclicError](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CyclicError.lean)
uses the span of the first n powers of L on one square vector v.
This span stabilizes by dimension, and D is an automorphism on it.
Consequently, if f kills every LⁱDv for 0 ≤ i < n, it kills v.

[InflatedCollar](../Foundations/NumberTheory/AbelianSurfaces/Scalar/InflatedCollar.lean)
uses actual iterated substitution on the two rows of the arithmetic
comparison. A surviving thread would give the exact error

    k f(LⁱDv) − f(Lⁱv).

Hence every fixed test with f(v) nonzero has at least one inflation
index below n where the absolute error eventually exceeds every bound.
The test can be adjusted by any multiple of length independently at
every width. The quantifier over adjustments comes after the width.
No rotation of the letter pair is needed.

## Final signed-count comparison

[StripCount](../Foundations/NumberTheory/AbelianSurfaces/Scalar/StripCount.lean)
evaluates a-edges with weight +1 on the bottom row and −1 elsewhere.
Each occupied square contributes exactly two, and this evaluation is
bounded above by the signed coefficient norm. If full frames fail,
one compatible thread gives value 2w at every width w. Every fixed
closed chain X has inflated norm at most βʲ for sufficiently large j,
by every_closed_slow. Thus, on that thread, for every such X,

    ‖strip(w) − inflⱼ X‖₁ ≥ 2w − βʲ ≥ βʲ     when w ≥ βʲ.

This is a conditional separation theorem for the constructed strips.
It supplies no example of a surface with positive exponent. The two
counts concern different chains. No argument here forces the growing
strips to coincide with the inflation of one fixed balanced pair.
Universal geometric return, cuspidal GL₄ spin transfer and automorphic
descent remain unproved in this development.
