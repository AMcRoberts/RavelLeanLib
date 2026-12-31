# Abelian surfaces and modular reconstruction

**Ravel Project, various models**

The [paper](HeckeProfiles.pdf) explains the Lean proofs. The [marked-frame guide](SurfaceSheetReadings.md) follows the construction from the two point counts through the symplectic Hecke equations and Archimedean descent. The [degree-four specialization](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L882) uses the same model to construct a finite-adelic GL₄ profile.

This guide covers the arithmetic runtime. It implements local arithmetic, reconstruction of rational weight-two elliptic models and genus-two reconstruction from suitable pairs of modular differentials. The last construction takes a quadratic newform orbit or two rational newforms at the same level.

## Running the library

From RavelLeanLib run

```sh
scripts/build_surface_arithmetic.sh
python3 -B Implementation/NumberTheory/test_surfaces.py
echo '{"op":"modular_curve","level":23,"orbits":[0],"bound":47}' | python3 -B Implementation/NumberTheory/surfaces.py
```

The full build uses the project toolchain and Mathlib. The runtime-only
build uses `--runtime-only` and compiles the Lean recurrence to native code.
The front end uses Python 3, SymPy and PARI/GP. It looks under PARI_PREFIX,
the project face-oracle installation, then PATH. The JSON command accepts
one record or a list. Inputs to GP are integer vectors, never user code.

## Public operations

Indices of newform orbits start at zero. Integer polynomial coefficient
lists are in ascending order except for the monic characteristic polynomials
in two-prime witnesses. Euler factors store four coefficients after the
constant 1. An unknown factor gives null at multiples of its prime.

| op | Inputs | Output |
| --- | --- | --- |
| newforms | level, bound | Rational normalized weight-two newforms, coefficients from n=1 |
| recover | level, coefficients, height | Integral elliptic representative, level and Sturm comparison |
| recover_product | levels, coefficients, height | Compatible pairs of rational newforms and elliptic search results |
| modular_sources | level, bound | Trivial-character new orbits of degrees 1 and 2 and their local factors |
| modular_curve | level, orbits, bound | Genus-two reconstruction from a degree-two orbit or two rational orbits |
| elliptic | model, bound, verify_forms | Local factors, conductor, bad reduction, optional newform computation |
| product | left, right, bound, verify_forms | Degree-four product and independent coefficient convolution |
| even | cubic, bound, verify_forms | Split sextic, elliptic quotients and good-prime comparison |
| genus2 | P, optional Q, bound | Curve y²+Qy=P, good factors, reduction data and two-prime test |
| ratio | poly, num, den, bound | Minimal polynomial of a field element and quartic branch construction |
| local_wd | F, N, inertia | Invariant kernel, restricted Frobenius and its reciprocal polynomial |
| euler | factors, bound | Native Lean expansion of a supplied prime table |

The elliptic model order is [a1,a2,a3,a4,a6]. The even case takes
[a,b,c] for t³+a t²+b t+c. The two quotient maps use t=x² with
Y=y or Z=xy. The second curve Z²=t(t³+a t²+b t+c) takes Weierstrass
coordinates c/t and cZ/t². The maps give independent pullbacks of
the two differentials in characteristic zero. At odd good primes the
character sum identity in `even_cover` follows by counting square roots
in each fiber. The elliptic product supplies the bad factors in this case.

For a rational newform the reverse search enumerates a1,a3 in {0,1},
a2 in {−1,0,1}, and max(|a4|,|a6|) up to height. It requires the
input prefix to agree with a degree-one new eigenform through at least
the Sturm bound. The elliptic form is checked again with mffromell.
A matched model represents an isogeny class. Search exhaustion is only
a statement about the box. Product recovery retains all compatible pairs
at the supplied precision and component levels.

## Modular forms to curves

For two weight-two forms f,g take D=q d/dq and W=f Dg−g Df.
Solve W²=Σ cᵢ f^(6−i) g^i over the rationals. Both sides have weight
12 by the Rankin–Cohen transformation law. The computation uses
mfsturm([N,12]) and at least 16 coefficients. Set x=g/f and y=W/f³.
Then y²=Σ cᵢ x^i, and the two differential coefficients are Dx/y=f
and x Dx/y=g. Clearing denominators scales y, preserving the curve
over the rationals. This is the construction in [2]. Failure to find
a unique smooth sextic or quintic by this map leaves the modular
source available. Other realizations can exist.

At level 23 this gives y²=1−2x−23x²−50x³−58x⁴−32x⁵−11x⁶.
At level 37 the two rational orbits together give
y²=148−44x²−36x⁴−4x⁶. These are outputs of the same solver.
The arithmetic backend compares the curve's good factors with the
norm of the quadratic orbit or the product of rational factors.
The supplied modular sources also give factors at bad primes.
For standalone curves the implementation leaves 2 and bad-model primes
unknown. A negative conductor exponent from genus2red means unknown.
The local_wd routine works on rational matrices provided by the caller.
It checks stability and computes on the intersection of ker N and the
inertia-fixed space. It does not construct an arithmetic representation
from arbitrary matrices.

## Testing the generic branch

Write the good Frobenius polynomial as
X⁴+aX³+bX²+paX+p². Put D=a²−4(b−2p) and M=(b+2p)²−4pa².
For a rational product of elliptic curves D must be a square.
For the stronger test require p not dividing a and D,M,DM positive
nonsquares. If π is a root, t=π+p/π satisfies t²+at+b−2p=0.
Then M is the norm of t²−4p from Q(√D). Hence π generates a
quartic field K over that quadratic field. It is nonnormal, since the
two conjugate discriminants would otherwise have square product in
Q(√D). Consequently Q(√D) is its only quadratic subfield.

No positive power of π can be in that subfield. It would be real,
and all its conjugates would square to p raised to that power, contrary
to the presence of a p-adic unit root forced by p not dividing a.
Thus every positive Frobenius power still generates K. By specialization
of endomorphisms at good reduction, the geometric endomorphism algebra
embeds in K. Indeed all endomorphisms over the finite field closure are
defined over a finite extension, and the centralizer of that Frobenius
power on the rational Tate module has dimension four, already filled
by K. Two primes with different quadratic subfields force geometric
endomorphism algebra Q and ring Z. See [3] for this method. The function
returns witnesses, not a negative diagnosis when it finds none.

## What the computations verify

Lean proves the integer recurrence, determinant identities, quadratic norm formula, point-count algebra, finite-field character identity and rational reconstruction identities. PARI/GP and Python implement form search, Sturm comparison and arithmetic. The search uses the modular transformation law, Sturm theorem and specialization results as literature inputs. Matching a finite Euler table alone does not identify a full compatible system. See the [surface theorem](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean#L707) for the separate formal construction.

## References

1. [Modularity of abelian surfaces over Q](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces),
   research draft dated December 11, 2026, Definition 1.1, Theorem 1.2,
   sections 1.5 and 5. The draft leaves its byline blank. [Boyang Hu’s signed preprint and earlier project](../BIBLIOGRAPHY.md#abelian-surfaces-arithmetic-and-finite-survival) are listed separately in the bibliography.
2. Enrique González-Jiménez and Josep González,
   [Modular curves of genus 2](https://doi.org/10.1090/S0025-5718-02-01458-8),
   Mathematics of Computation 72 (2003), 397–418, Propositions 2.1 and 6.1.
3. Davide Lombardo, [Computing the geometric endomorphism ring of a genus 2 Jacobian](https://arxiv.org/abs/1610.09674), section 4.
4. Eichler–Shimura and the elliptic modularity theorem of Wiles, Taylor–Wiles
   and Breuil–Conrad–Diamond–Taylor. See Andrew Sutherland,
   [18.783, lecture 24](https://math.mit.edu/classes/18.783/2025/LectureNotes24.pdf).
5. Jacob Sturm, On the congruence of modular forms, Lecture Notes in Mathematics
   1240 (1987), 275–280. The PARI Group, [PARI/GP](https://pari.math.u-bordeaux.fr/).

See [Scalar return](ScalarReturn.md) for the finite-column proof and its remaining geometric inputs.
