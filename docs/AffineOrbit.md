# Affine quotients for the torsion orbit

Ravel Project, various models

This continues [the fourfold torsion orbit argument](AbsoluteOrbit.md).
The Lean namespace is `Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface`.

## The charts

Start with the original first-level torsion basis and the geometric
base change of A. For each n the endomorphism [pⁿ] is finite
(`multiplication_finite`). Finiteness of the p-torsion and surjectivity
of division imply finiteness of the kernel at every level by induction.
A closed fibre is a translate of that finite kernel on geometric points.
If the fibre contained another point, its complement of these finitely
many closed points would be a nonempty locally closed subset of a
Jacobson scheme and would contain another closed point. This proves
finiteness of the whole fibre. Properness and the open quasi-finite
locus then give the result on the entire scheme.

Choose an affine neighbourhood of the image of each coordinate under
[pⁿ]. Its inverse image is affine and stable under pⁿ-torsion. The
translation identities are scheme equalities, established on the
reduced base change using agreement at closed points. In FourfoldChart
the product is formed over the geometric base. A single element of
the finite subgroup Kₙ acts by its four translations, with the identity
and composition laws verified for the resulting morphisms.

## The quotient on a chart

For a product chart X let B be its global section ring. The group acts
on B by pullback. The local quotient is Spec of the fixed subring.
The inclusion of the fixed subring is integral by the orbit polynomial.
On prime spectra the resulting map is a topological quotient, and two
primes over the same point differ by a group element (`local_spectrum`).

The scheme projection is invariant. Every invariant morphism from
the affine chart to any affine target descends uniquely
(`descend_affine`). This uses the ring map of a morphism to an affine
scheme, whose image lies in the fixed subring. In particular each
[pⁿ] coordinate descends to the corresponding original affine
neighbourhood (`local_reverse`).

For nested charts the inclusions commute with the translation actions.
The descended arrows satisfy the composition law `quotient_cocycle`.
The maps to the original affine neighbourhoods commute with these arrows
by `reverse_square`.

## Principal restrictions

If a finite group acts on R, r is fixed and R → S is an equivariant
localization away from r, then S fixed by the group is the localization
of the fixed subring of R away from r (`invariant_localization`).
Write an invariant fraction with numerator b. Each difference between b
and a translate dies after multiplication by a power of r. A single
exponent works because the group is finite. Multiplying the numerator
and denominator by that power gives a fixed numerator. The proof
allows zero divisors and does not average over the group.

## Global continuation

[Global geometric isogenies](GlobalOrbit.md) proves the open-immersion
and intersection identities, glues the diagrams, descends the group law
and identifies the kernel. It also records the scope of the arithmetic
consequence.
