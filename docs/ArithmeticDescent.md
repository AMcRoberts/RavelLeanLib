# Descent of the ordered-frame quotients to a single number field

Ravel Project, various models

The main Lean statements are
[Surface.actual_descent](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ArithmeticReturn.lean)
and [Surface.principal_descent](../Foundations/NumberTheory/AbelianSurfaces/Scalar/PrincipalDescent.lean).
They apply the [Pisot–Tate transfer](PisotTate.md) to the
[global geometric isogenies](GlobalOrbit.md).

## What descends

Write Ω for the algebraic closure of ℚ and let L be an intermediate field.
Use H = Gal(Ω/L) in the construction of the ordered-frame orbit kernels.
For each n, the quotient Yₙ over Ω now has a model Dₙ over L. There is a
canonical comparison

    Dₙ ×_L Ω ≅ Yₙ

as commutative group schemes. At each depth there is a finite, flat,
surjective homomorphism D₀ → Dₙ over L. Its base change is identified
with the homomorphism Y₀ → Yₙ obtained from the original projection
using the level-zero isomorphism A⁴ ≅ Y₀. The schemes Dₙ are proper and
smooth, and are integral both over L and after extension to Ω.

For the return argument L is fixed to the field of the ordered p²-frame.
The earlier principal-subgroup calculation proves that L is a number
field and that its fixing subgroup is exactly the subgroup used in the
uniform Tate comparison. The prime, source and number field do not vary
with n.

## How the model is constructed

### Motion on the quotient

FieldMotion fixes the four coordinates over ℚ and moves the geometric
base by a field automorphism. Conjugation permutes the translations
by the orbit kernel because that kernel is H-stable. The universal
property of the projection therefore induces the motion on Yₙ.
OrbitMotion derives the identity, composition and geometric-point
formulas. In particular the choices agree with the original action on
torsion tuples.

### Coordinate rings and scalar extension

RationalPower proves that multiplication by pⁿ is finite over the
rational base by lifting fibres to Ω. This gives a cover indexed by
rational affine opens. On the geometric source above a box, the affine
pullback squares generate the section ring from constants and sections
fixed by H. RationalGenerators proves the resulting spanning statement.

The finite translations act on the same chart. The sum over translations
takes a fixed element to another H-fixed element since conjugation
permutes the summands. On translation invariants this sum multiplies
by the order of the kernel. Division by that order is legitimate in Ω.
Consequently the geometric quotient ring B is spanned over Ω by its
H-fixed elements.

FixedBaseChange chooses a basis from those elements. Uniqueness of
coordinates shows that the coefficients of every H-fixed vector lie
in L. This proves the pushout square of rings, equivalently

    Ω ⊗_L Bᴴ ≅ B.

The construction does not require B to be finite dimensional as a vector
space. ArithmeticChart identifies the scalar maps in this square with
the actual structure maps of the quotient chart.

### Gluing and group operations

ArithmeticOverlap proves that each restriction square is Cartesian.
Open immersions descend along the faithfully flat field extension.
Intersections can be checked after this surjective base change.
ArithmeticAtlas glues the resulting diagram of open immersions over L.
ArithmeticGluing identifies two copies of the same geometric atlas,
one covering the old quotient, the other covering the scalar extension
of the new model. EffectiveField proves the global pullback square and
invariance of its projection.

To descend the group structure one needs equality on arbitrary test
schemes. LocalConjugacy proves that two embeddings of Ω into a local
test ring agreeing on L differ by an element of H. The proof factors
a separable minimal polynomial and uses that all but at most one of the
linear factors are units. FieldDescent checks morphism equality on local
rings, retaining nilpotents. SemilinearGroup proves compatibility of
the group operations with motion on these tests using the original
faithfully flat product projection.

ArithmeticTests identifies arithmetic sections with equivariant
geometric sections. This presheaf of groups is represented by Dₙ,
so its operations give scheme morphisms. ArithmeticComparison checks
the group law against the canonical pullback group law. The isogeny
descends by the same morphism argument. Its finiteness follows by
properness and finite fibres, and flatness by faithfully flat descent.

## Return and scope

With scalar geometric endomorphisms, one group-scheme isomorphism
Dₙ ≅ Dₘ with m < n forces a geometric return. The single-return
argument and the two Pisot tuple test then give absolute irreducibility
after every finite-index restriction and all three Galois comparisons.

Accordingly, failure forces all depths to be pairwise nonisomorphic
over the same number field. This is the precise place where a proof
of finiteness in the fixed isogeny class would force the desired
repetition. The current Lean proof constructs the family and proves
that implication. It has not established the finiteness assertion.

The descent proved here concerns algebraic group schemes and isogenies.
The global cuspidal GL₄ spin transfer and descent of automorphic
representations in the modularity manuscript remain separate proof
obligations.
