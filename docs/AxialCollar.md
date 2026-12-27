# The endpoint calculation on matched arithmetic cuts

Ravel Project, various models

[CutTransport](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CutTransport.lean)
puts the geometric maps on a common group.
[CutMoment](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CutMoment.lean)
computes the endpoint and first moment.
[AxialCollar](../Foundations/NumberTheory/AbelianSurfaces/Scalar/AxialCollar.lean)
uses the project's original faithful_vanish_of_collar theorem on the sixteen
axial directions. See [MatchedCuts](MatchedCuts.md) for the construction
and [PrimeBalance](PrimeBalance.md) for the exponent r.

## Two different inputs in the Pisot proof

In RecurrentLoops.loop_area, the identity copy_tel telescopes a discrete
derivative along two copies with matching endpoints. Its expansion contains
two terms. The argument cancels one of them using a zero pairing against
the loop moment. Only then does a bound on the two short end pieces
control the term growing with length.

NoRealTrap.only_length chooses a functional from the annihilator of the
moments of slow closed chains. It subtracts the length component and uses
slow_comp on the matched copies. Inflation preserves this slowness, so
the functional kills the moments of the inflated loops as well. This is
the source of the zero pairing. SlowSpan.all_slow_of_annihilator uses
duality to turn the calculation into a spanning theorem.

## Compute the geometric motion before taking a moment

Fix a window of width w at m ≥ M+w. On the pʷ-torsion of the quotient
at m, first invert the match of gap j and then apply the actual canonical
geometric backward homomorphism. Denote the resulting endomorphism by Tⱼ.
Writing x = Qₘ(u+v), with u in K at depth m+w and pʷv = 0, gives

    Tⱼ x = Qₘ(u+pʲv).

The identities T₀ = 1 and Tᵢ Tⱼ = Tᵢ₊ⱼ hold. The map P = T_w is an
idempotent, Tⱼ = P for j ≥ w, and

    Tⱼ x = Px + pʲ(x−Px).

The kernel of P is precisely the image of the original pʷ-torsion. This
uses the geometric backward map, whereas using the match in both places
would give the identity at every j.

## Endpoint and area

Take bᵢ(x) equal to one when Tᵢx differs from Px and zero otherwise.
This is a real indicator on the trajectory. Let eᵢ = bᵢ − bᵢ₊₁.
Summing the discrete derivative and then its first moment gives

    |Σ eᵢ| = |b₀ − b_w| ≤ 1,
    Σ (i+1)eᵢ = Σ bᵢ − w b_w = Σ bᵢ,

where 0 ≤ i < w. The first inequality is uniform in w, m, and the point.
The second equality uses T_w = P. The moment here measures elapsed
steps before stabilization. It is distinct from the vector of Laurent
chain moments on the substitution side.

## Optimize over every lift

For each axial p-torsion tuple a, let c(a) be zero if it belongs to the
union W of the kernels, and one otherwise. Set w = k+1 and m = M+w.
Consider every v with pᵏv = a and x = Qₘ(v). Then

    min_v Σ (i+1)eᵢ(x) = w c(a).

If a belongs to W, maximality puts it in K at depth M. Lift it within
the kernels through k levels. Its class at m vanishes. If a lies outside
W, then pᵏx is nonzero for every lift. Since Px = 0, every step before
w contributes one. Existence of lifts follows from the Tate basis.
The theorems axial_area and axial_attained give the lower bound and
the attaining lift separately.

## Consequence for universal return

The sixteen evaluations on c are faithful. The theorem axial_collar
applies the same faithful_vanish_of_collar as the Pisot proof. It proves
that arbitrarily wide lifts with uniformly bounded first moment in each
direction are equivalent to full frames. For scalar geometric endomorphisms
this is equivalent to r = 0.

The endpoint cap alone holds in both branches of the calculation. A
surviving direction would have e concentrated at the last step, with
total one and moment w. This is a conditional calculation, not an
example of an abelian surface realizing positive r. A proof of the
arithmetic annihilation or an independent argument forcing the needed
moment bound is still required. No global cuspidal GL₄ transfer or
automorphic descent is deduced from the endpoint cap.
