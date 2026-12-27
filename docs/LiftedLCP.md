# A linear carrier for information retained at first coincidence

Ravel Project, various models

The main declaration is [rank_lifted_LCP](../Foundations/NumberTheory/AbelianSurfaces/Scalar/HistoryRepresentation.lean).
It continues the [S-adic arithmetic energy calculation](AdelicPrefixGrowth.md).
Fix a common irreducible Pisot matrix M on at least two letters, a prime
p dividing its determinant, and a surface with the project's first-level
Tate data. No hypothesis about the value of the arithmetic growth
exponent is needed.

## A first-exit history

[ExitCarrier](../Foundations/NumberTheory/AbelianSurfaces/Scalar/ExitCarrier.lean)
records the two occurrence indices at each step. If v is the initial
integer displacement and u is the accumulated difference of the two
prefix vectors, the final offset after l steps is Mˡv − u. At first
coincidence u = Mˡv. The signed vector (v,−u) belongs to

    Kₗ = ker [(x,y) ↦ Mˡx + y].

The map x ↦ (x,−Mˡx) is an integral linear isomorphism onto Kₗ.
Rational independence of lengths identifies Kₗ with the entire integer
kernel of the two-stage length observation (βˡℓ,ℓ). The original letter
length observation has zero integer kernel. Consequently every original
length-preserving projection sends the signed history to zero.

[LiftedCarrier](../Foundations/NumberTheory/AbelianSurfaces/Scalar/LiftedCarrier.lean)
places the matched pair inside an actual overlap interval using the
strict order of prefix positions. It constructs a common lattice packet
and a starting vector v with some coordinate prime to p. Every family
member has a first-exit path from that state. For every such path, the
arithmetic loss group embeds additively into the group of readings on
Kₗ. Evaluation at (v,−u) is a left inverse. The embedding agrees with
the normalized decoder on every representative of each loss class.
A nonzero reading cannot factor through the physical projection.

## One compatible reading

[CoherentCarrier](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CoherentCarrier.lean)
uses the exact order pᵏ of the depth-k basis frame at orbit stage zero.
This forces the integer row coefficients to be additive modulo pᵏ
and normalized at v. Compactness gives one subsequence converging on
the countable lattice. Its limit H is additive with H(v) = 1. At any
fixed precision and displacement the finite readings agree eventually,
after the Tate transition, simultaneously for every quotient stage
and thread. The proof constructs a subsequential limit and makes no
uniqueness assertion for the limit row.

## Where the exponent lives

Let X be the fourth power of the geometric point group. Let W be the
union of the increasing ordered-frame orbit kernels. Let D be the
rational p-adic matrix algebra of the Galois subgroup fixing the p²
frame, in the project's dual coordinates. [StableCarrier](../Foundations/NumberTheory/AbelianSurfaces/Scalar/StableCarrier.lean)
constructs an isomorphism of integral p-adic modules

    Tₚ(X/W) ≃ M₄(ℤₚ) / (M₄(ℤₚ) ∩ D).

This is a quotient of modules. Surjectivity uses p-divisibility of W
to correct representatives one level at a time. For the kernel, the
maximal absorbed first layer gives a single delay M₀ valid at every
depth. Scaling by p raised to M₀ aligns the orbit levels. The
compatible-limit argument puts the scaled matrix in the rational
action span and saturation cancels the scale. The reverse inclusion
uses one common denominator for the original matrix.

[CarrierRank](../Foundations/NumberTheory/AbelianSurfaces/Scalar/CarrierRank.lean)
lifts a basis of the first stable layer and proves that the free
ℤₚ-rank is precisely r, where the eventual loss count is p^(rk).
The stable readings on the history kernel are exactly

    (z,−Mˡz) ↦ H(z) y,    y ∈ Tₚ(X/W).

Evaluation at the first-exit vector recovers y. This identifies the
rank of the observed submodule, independently of the orbit stage and
exit depth. The finite-stage limit readings intertwine the Galois
action of the frame-fixing subgroup.

Positive r is equivalent to a single thread whose readings at this
exit have order pᵏ at every positive depth k and every quotient stage.
The original no-carrier theorem alone does not exclude these readings.
The universal scalar-surface claim still requires proving the saturated
action algebra fills the matrix lattice. Global automorphic transfer
and descent are separate from this identification.

## Testing the two Pisot actions on first-exit readings

Write R(X) for the stable first-exit reading of an integral matrix X.
The identity has R(I) = R(0) because the saturated Galois algebra
contains the identity. For any integral matrix T, the update
R(X) ↦ R(TX) is single-valued exactly when T belongs to the saturated
algebra. Necessity follows by applying the proposed update to the two
representatives I and 0. For sufficiency, R(X) = R(Y) puts X − Y in
the saturated algebra, which is closed under left multiplication by T.

For the existing pair of incidence tests, the theorem
`paired_history_iff` gives equivalence with `uniformFrames`.
It suffices to prove zero readback for the two matrices themselves.
The verified offset transport acts on the history argument of R(X).
The proposed incidence update acts on the matrix X, so a proof of its
descent must connect those operations using arithmetic information.
