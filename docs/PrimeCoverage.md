# From good primes to the rank-four packet tests

Ravel Project, various models

This part of the scalar-endomorphism argument addresses a precise question in
[Modularity of abelian surfaces over Q, December 11 draft](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces).
When can a proposed split or twist agree with the surface at every good
prime? The argument below works with full quartic characteristic polynomials.
The distinction from one trace per prime matters.

The Lean files are under `Foundations/NumberTheory/AbelianSurfaces/Scalar`.
The statements about representations apply to the specified actions.
The surface versions use a basis of the rank-four integral module.

## Reaching a prescribed element

Let F be a number field, p a coefficient prime and S any finite set of
finite places. For a continuous surjection q from the absolute Galois
group of F to a finite discrete group D and any x in D,
`Surface.good_power_density` gives a place v outside S and above no p,
and a natural number n such that

    q(Frob_v)^n is conjugate to x.

Here Frob is the chosen geometric Frobenius lift. There is no assertion
that n equals one. This weaker coverage suffices because the polynomial
of a matrix determines the traces of all its powers.

### A finite detector

Fix x. For each subset T of the subgroups that omit x, let H_T be their
intersection, taking H_empty = D, and put

    w_T = (-1)^|T| |H_T|.

Inclusion-exclusion counts the elements y whose cyclic subgroup contains
x. Indeed y is in a subgroup omitting x exactly when its own cyclic
subgroup omits x. Consequently the sum of the weights is positive,
since y = x contributes. For g in D, the number of u with
u⁻¹ g u in H is |H| times the number of fixed cosets in D/H.
Applying the same inclusion-exclusion to u⁻¹ g^k u shows that

    Σ_T w_T Fix(g^k on D/H_T) = 0  for all k ≥ 1

whenever no power of g is conjugate to x. This is `CyclicDetector.cancellation`.

### The prime argument

Take the fixed field L_T of the inverse image of H_T. Its embeddings
are indexed by the cosets. Choose an integral element separating each
pair of distinct embeddings. The nonzero difference excludes only
finitely many base primes by contraction of its principal ideal. After
excluding the union, the embeddings remain distinct under reduction.
For each prime w above v there are at most d_w possible residue embeddings,
where d_w is its residue degree. The total number of embeddings is the
extension degree, equal to Σ_w e_w d_w. Since each ramification index
is at least one, the upper bounds have to be equalities. Frobenius
therefore has one cycle of length d_w per w.

For the count a_T(v,d) of primes of degree d above v, the fixed count
at k is Σ_{d|k} d a_T(v,d). Induction on k now shows that missing x
forces Σ_T w_T a_T(v,d) = 0 for every d. This argument is implemented
in DetectorFields, DistinctReductions, ResidueFibres, ResidueCycles,
FrobeniusCycles and DetectorDegrees.

If every remaining v missed x, the local factors of

    Π_T ζ_{L_T}(s)^w_T

would cancel outside finitely many places. The remaining finite product
has a finite nonzero limit at one. But multiplication by
(s−1)^(Σ_T w_T) gives a nonzero limit by the positive Dedekind residues,
contradicting that finite limit. IdealSeries and IdealEuler establish
the ideal sum and Euler product, PrimeFibres groups the factors by
relative degree, and DetectorPole and WeightedEuler prove the contradiction
using Mathlib's number field residue theorem. CyclicCoverage handles the
finite exclusions and inversion for geometric Frobenius.

## What transfers

For two continuous rank-four actions over a Hausdorff topological field,
a discrepancy of traces persists on an open coset of an open normal
subgroup. Apply the theorem to that quotient. A conjugate Frobenius
power in the coset contradicts equality of the good characteristic
polynomials by the power-trace identities. Thus `Surface.trace_from_good`
gives global equality of traces. This removes the missed-open-set
alternative for polynomial comparison. It does not upgrade equality of
the first trace at good places by itself.

* `Surface.split_good_prime` gives a good polynomial discrepancy for a
  proposed continuous two-plus-two split unless semisimplicity fails
  or a nonscalar intertwiner exists.
* `Boundary.residual_alternatives` replaces the former sample-table input.
  Given the two locally constant characters and a residual unit of
  prime order q > 3 with q not dividing the specified exponent, the
  indicated torus and J image tests force a good place excluding the
  two Levi readings.
* `Surface.good_correction` uses a nonsingular trace Gram matrix on the
  normal core. For two global actions with matching good polynomials
  on restriction to F it produces a unique character trivial over F
  and a single change of basis identifying the second action with the
  twist of the first. The character is continuous and of finite order.
  This compares given Galois actions.

## Residual witnesses and self-twists

Write S for simultaneous exchange of the two e and two f coordinates,
J for the standard symplectic matrix, and T = I + E_{e₁,f₁}. Left and
right multiplication of T−I by words in S and J gives every matrix
unit. Thus differences of actual group words span the entire matrix
algebra. Sixteen words have invertible trace Gram matrix. Its integral
determinant reduces to a nonzero element and so stays nonzero in the
fraction field and every coefficient extension.

With these three images over F, `Surface.split_or_missing` forces a
good polynomial discrepancy. With the images on the normal core,
`Surface.character_of_three` supplies the Gram input to descent.

There is an additional issue for a self-twist. The three lifts must land
in the kernel of the character. Add the symplectic matrix U whose
diagonal blocks are [[1,1],[0,1]] and its inverse transpose. The traces
of T, JT, UJT and SUJT are 4, 1, 1 and −1. Where the reduced trace
is nonzero the lifted trace is nonzero, so the self-twist identity forces
the character to take the value one. At p = 2 replace the first reading
by JT times the conjugate of T by US. Its trace is 3, and characters
are constant on conjugacy classes. Dividing character values now puts
S, J and T in the kernel in every characteristic. Their Gram test
gives a nonzero trace in every translated coset, forcing the character
to be trivial. Hence `Surface.twist_of_four` detects every nontrivial
continuous twist at some good place with these four residual witnesses.

## Scope of the comparison

The prime theorem requires no residual image assumption. The explicit
matrix tests require the indicated lifts. They have not been obtained
for every surface. The construction also does not produce the required
automorphic cohomology classes, cuspidal GL₄ representation or global
automorphic descent from an arbitrary surface. Those are distinct from
comparison and character correction of existing Galois representations.
