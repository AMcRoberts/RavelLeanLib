# Repeated cuts in the arithmetic isogeny tower

Ravel Project, various models

The main Lean theorem is [matched_windows](../Foundations/NumberTheory/AbelianSurfaces/Scalar/WindowComparison.lean).
It compares the actual geometric homomorphisms with an explicit family of
matches on the complete torsion of the arithmetic models over the frame
field. The exponent is the same one as in [the action algebra calculation](PrimeBalance.md).

## Two rows at an arbitrary separation

Use the notation of [the return law](ReturnGrowth.md). Write X for the
geometric points of the fourth power of the surface, Kₙ for the ordered
frame kernel, W for their increasing union, and Qₙ for the quotient.
Let M be a depth maximizing |Kₙ ∩ X[p]|. Fix a window k, starting depth
m ≥ M+k, and gap j ≥ 0. There is a Galois-equivariant additive bijection
from the entire pᵏ-torsion at m+j to the entire pᵏ-torsion at m.

    Qₘ₊ⱼ(u+v)  ↦  Qₘ(pʲu+v),     u ∈ W,   pᵏv = 0.

To see coverage, take any lift x of a source point. Then pᵏx belongs to
K at depth m+j. Since multiplication by p maps each kernel onto the
previous one, choose u in the kernel at depth m+j+k with pᵏu = pᵏx.
Take v = x−u. The target is covered by the same construction followed
by lifting its first summand through j additional levels.

To see independence of representatives, suppose u+v lies in Kₘ.
Then v lies in W. The maximal first layer and induction imply that v
lies in K at depth M+k, hence in Kₘ. Thus u and v vanish separately
in the quotient. For u in W the same first-layer argument gives

    pʲu ∈ Kₘ   iff   u ∈ Kₘ₊ⱼ.

Indeed lift pu one step within the kernels and subtract the lift from
u. The difference belongs to W[p] and is already in K at depth M.
Iterate this calculation. Applying the two equivalences to differences
gives precisely the same equality relation in the two rows.

Addition, the frame-field Galois action, restriction to a narrower
window and composition of successive matches all respect the formula.
See ArithmeticCuts, MatchedCuts and WindowComparison. Each statement
about torsion concerns geometric points with their Galois action.

## Exact comparison with algebraic maps

Assume scalar geometric endomorphisms and j > 0. Write B for the match
and let f be any geometric group homomorphism from the later quotient
to the earlier one. For D = B−f on the source window, count the distinct
values of D, including zero. This counts the image of a homomorphism,
not the number of points where two functions differ.

If f(Qₘ₊ⱼ(v)) = Qₘ(v) for v killed by pᵏ, then Qₘ(v) = 0. Induct on k.
Applying the equality to pv gives pv in Kₘ. Lift pv to w in Kₘ₊₁ with
pw = pv. The class of w is zero in the source since j ≥ 1. The difference
v−w is killed by p, so the earlier scalar corner theorem forces f to
kill its source class. This proves the claim.

For each element of Qₘ(X[pᵏ]) choose one representative v. The preceding
claim on differences shows that distinct elements give distinct values
of D. Conversely the actual canonical backward homomorphism acts by
multiplication by pʲ on both summands. Its difference from B is exactly
Qₘ((1−pʲ)v), in Qₘ(X[pᵏ]). Thus the minimum is attained and equals

    min_f |image(B−f)| = |Qₘ(X[pᵏ])| = p^(rk).

The earlier arithmetic descent constructs the canonical map over the
frame field. The lower bound allowed all geometric maps.

## Where the comparison stands

The Pisot proof uses agreement at two cuts and a bound on the endpoint
contribution independent of the intervening length. Here the full cuts
agree as finite Galois modules. In the estimate above k can grow while
j stays equal to one, but m must grow with k. The equality does not
provide a bound independent of k. A proof that the minimum stays bounded
on an unbounded sequence of widths would force r = 0. Assuming that an
exact match comes from a geometric homomorphism would insert this
conclusion into the proof. No such premise is used here.

Universal geometric return for the scalar surfaces and the construction
of global automorphic representations remain open in this development.
