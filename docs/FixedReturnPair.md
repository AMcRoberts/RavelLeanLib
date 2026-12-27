# A fixed arithmetic return pair

Ravel Project, various models

The main construction is [fixed_chain_tower](../Foundations/NumberTheory/AbelianSurfaces/Scalar/FixedChainTower.lean).
The precise occurrence calculation is [signed_prefix_collision](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ReturnPrefixes.lean).
This extends [the earlier comparison](PisotCancellation.md) by fixing
the two words before choosing a Tate thread, an arithmetic depth or
an inflation level.

## Source and boundary

Let σ be an irreducible Pisot substitution on at least two letters,
with inflation β and positive length vector ℓ. Choose any distinct
letters a and b and any source letter. Primitivity gives one power in
which every image contains every letter. Iterating it produces three
consecutive blocks. Take a in the first, b in the second, and a in the
third. This yields a legal contiguous segment W = ya, where y starts
with a and contains b. There is no first-return requirement.

Use the balanced pair of paths Wy and yW, both starting at zero. The
signed difference X has boundary zero since the paths have the same
letter-count vector. Legality is required of W. The two concatenations
serve as chains, as in the proof of NoRealTrap.no_real_trap. The project
theorem every_closed_slow applies directly to X and gives

    ‖infl(σ,k,X)‖₁ / βᵏ → 0.

## An arithmetic reading of the same pair

In the positive-exponent branch of the scalar surface tower, choose the
persistent axial Tate thread. Its t-th reading has order pᵗ on every
quotient. Put h = count_b(y) and choose t = h+1. Then 0 < h < pᵗ.
Thus h times the projected reading z is nonzero even when p divides h.
The words and t stay fixed at every refinement.

The tag at a parent position v is one if v_b z = h z and zero otherwise.
This is an observation chosen from the arithmetic data. It keeps the
ancestral position. Under any further j levels of the isogeny tower, the
actual backward map takes each lifted position reading to the original
reading.

In Wy and yW cancel the common prefix y. The two remaining copies of y
differ by a translation by the unit vector at a. Their tags agree since
a and b differ. The remaining a-edges start at ab(y) and 2 ab(y).
Their tags are one and zero. Thus the tagged signed count at the source
is exactly one on a and zero on every other letter.

## Two evaluations of one expansion

ReturnExpansion.expansionRead sums over the signed parent coefficients
and the complete substitution word of each parent. Each term retains
the parent letter and position and the child letter and position.
Each child is weighted by its actual tile length.

With the tag inherited from the parent, the value is exactly βᵏ ℓₐ,
because all descendants of the selected a-edge have that total length.
With any test of absolute value at most one depending only on placed
children, the value in absolute terms is at most

    (Σ ℓᵢ) ‖infl(σ,k,X)‖₁.

The bound is uniform in the test, even if it varies with k. For all
sufficiently large k it is at most βᵏ ℓₐ / 2. These are evaluations of
the same expansion of the same fixed X. Only the second is controlled
by the signed norm after merging equal child positions.

## The actual collisions

The strict gap forces opposite signs at a common child label and position.
To prove it, mark a child position when some positive contribution there
has tag one. If no such position has a negative contribution with tag
zero, this child-only test dominates the parent test term by term. That
contradicts the bound. Thus at every sufficiently deep level some common
child receives a positive term with tag one and a negative term with tag
zero. The parent phases stay distinct under the backward readings from
every higher arithmetic level.

The proof recovers literal indices r and s in σᵏ(i) and σᵏ(j) for these
two contributions. Writing M for the incidence matrix, the common
position w satisfies

    Mᵏ v + cut(σᵏ(i),r) = w = Mᵏ u + cut(σᵏ(j),s).

Hence the second prefix minus the first is Mᵏ(v−u). The nonzero
determinant gives uniqueness of the integer preimage, including for
nonunits. Dropping the prefixes would incorrectly imply v = u.

## Scope of the conclusion

The original Pisot fast-growth proof counts tiles whose coefficients
survive merging. Here the inherited fast reading separates terms that
merge. In fact the calculation works for any additive group with h z
nonzero. The positive-exponent branch supplies such a reading compatible
with the tower. The result does not assert that this branch occurs on a
surface. The fast estimate is not a lower bound on the untagged signed
norm. Universal exclusion of positive r, global cuspidal GL₄ spin
transfer and automorphic descent remain unproved.
