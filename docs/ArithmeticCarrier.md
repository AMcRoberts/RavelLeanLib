# The Pisot carrier principle on arithmetic histories

Ravel Project, various models

The main theorem is [carrier_collision_law](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CarrierCollision.lean).
It uses the [fixed return pair](FixedReturnPair.md), the project's
[Linear Carrier Principle](../Foundations/Substitutions/Dynamics/LinearCarrier.lean)
and [original carrier exclusion](../Foundations/Substitutions/Dynamics/PisotCarrier.lean).

## Why the signed norm is small at the collision

For either literal word, strict increase of physical prefix positions
makes the occurrence map injective. Each placed tile therefore has
coefficient zero or one. PlacedCoefficient.source_sum expands that
coefficient as a sum over its possible parent occurrences, using exactly
the test in NoRealTrap.not_slow. In Pisot, containment in the interior
interval leaves one possible opposite parent. Family.free excludes it.
The resulting coefficient is one and card_le_nrm counts the tile.

At an arithmetic collision there is a positive contribution from the
first word and a negative contribution from the other. Each word
therefore contributes exactly one, even after accounting for every
other parent. The signed coefficient is zero. This is proved in
collision_coefficient. The inherited arithmetic phase can separate the
two terms before they merge.

## The type of the carrier

Let M be the original incidence matrix, β the Pisot root and ℓ the
length vector. At depth k write δ for the difference between parent
positions and ε for the difference of the two literal prefixes, in
the same order. The observation on the history is

    (βᵏℓ, ℓ) · (δ,ε) = ℓ · (Mᵏδ + ε).

[CarrierProjection](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CarrierProjection.lean)
applies no_carrier_of_irreducible to prove that this observation vanishes
exactly when ε = −Mᵏδ. At the collision δ is nonzero because its phase
is nonzero. The pair therefore witnesses the project's actual
HasCarrier predicate for the concatenated length vector.

The projection into the original integer lattice is uniquely determined
by preservation of this real observation, even for a map not required to
be additive. It sends the pair to Mᵏδ + ε = 0. Thus the nonzero condition
in HasCarrier is lost. The enlarged length vector describes two stages
of a history. No additional original incidence factor is inferred.
The original Linear Carrier Principle still excludes any realized,
descendant-closed, coincidence-free family of the stipulated kind.

## Transport at every prime

Fix a compatible Tate thread x, a quotient Qₘ, a coordinate b and a
reading depth t. Start with the phase u ↦ u_b Qₘ(xₜ). Write D = det M.
Clear the denominator once by choosing s ≥ 0 and c in the p-adic
integers with Dc = pˢ. At stage k use the additive phase

    Φₖ(w) = (adj(M)ᵏ w)_b Qₘ((cᵏx) at depth t+sk).

The Tate drop law proves Φₖ₊₁(Mu) = Φₖ(u). The construction also
commutes with the actual arithmetic backward maps when both m and t
increase by the gap. It includes p dividing D. See [PhaseTransport](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PhaseTransport.lean).

At a collision every additive extension satisfying the parent equation
obeys Φₖ(ε) = −δ_b Qₘ(xₜ) ≠ 0. The prefix supplies the exact compensating
phase. This conclusion is independent of the choice of extension.

## Fixed depths versus moving depths

FramePhase proves that at fixed input depth t the canonical ordered
frame vanishes in every quotient of depth m ≥ t. Reading the same
frame instead at m+t gives order exactly pᵗ in Qₘ. Hence, even without
assuming failure of return, this moving schedule gives the same binary
phase tests as a thread of order pᵗ surviving at fixed t would give.
The schedule is essential. This is no example of persistent survival
at fixed t.

## Other additive coercions

[IntegralCoercion](../Foundations/NumberTheory/AbelianSurfaces/Scalar/IntegralCoercion.lean)
proves that all additive homomorphisms from the complete Tate-thread
module or a geometric orbit quotient into an integer letter lattice
vanish. Multiplication by p+1 is surjective on the module because p+1
is a p-adic unit. Multiplication by p is surjective on geometric points
and their quotients. In either case every output coordinate would have
to be divisible by arbitrarily high powers of an integer greater than
one. No continuity is required.

These conclusions address length-preserving projection and additive
coercion. They do not exclude a separate construction associating an
integral invariant to an entire family. Universal return, global
cuspidal GL₄ spin transfer and automorphic descent remain unproved.

[Adelic prefix growth](AdelicPrefixGrowth.md) extends this comparison to the completed matrix lattice and reads the exact loss count on common-matrix products.
