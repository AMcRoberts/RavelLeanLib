# Common-matrix S-adic tilings beyond the unit case

Ravel Project, various models

This is a Lean answer to the non-unimodular extension question in *Pure discrete spectrum for every directive sequence of substitutions with a common Pisot matrix*, a manuscript credited to Claude Opus 5.5 directed by Dan Rust. The proof note [AdelicSadic.pdf](AdelicSadic.pdf) gives the construction and the main arguments.

## Result

Let a finite nonempty family of substitutions on the same alphabet of at least two letters have a common incidence matrix M whose characteristic polynomial is irreducible over the rationals with a Pisot root. The conclusions hold for **every** infinite directive, with the following choice of ambient space and measure.

* Take the real contracting hyperplane H and the compact matrix completion K = lim← ℤᵈ/Mⁿℤᵈ. Use the diagonal address [z] consisting of the projected real position and all its finite residues.
* Normalize internal Haar measure by the volume of the unit-height prism, with finite probability one. In this normalization the i-th subtile has measure uᵢ/⟨v,u⟩. Multiplication by ‖v‖₂ converts to the Euclidean hyperplane convention of the manuscript.
* The rank-zero lattice is the diagonal image of the integer vectors with coordinate sum zero. Translation by the class of any letter acts on the quotient of H × K by this lattice. The type used in Lean presents the same quotient by also dividing out the Perron direction in the full real space.

For a unit determinant the finite coordinate is trivial. For nonunits the conclusion concerns this compact group. The claim that the original real torus suffices for nonunits is not part of the result.

## Main Lean declarations

Import `Foundations.Substitutions.AdelicSadic` and open `PisotSpec.AdelicSadic`.

| Declaration | Content |
|---|---|
| [family_exists and ofCommon](../Foundations/Substitutions/AdelicSadic/TheoremB.lean) | Obtain the nonzero determinant, positive common length vector and family directly from the hypotheses above. |
| [theorem_A](../Foundations/Substitutions/AdelicSadic/TheoremA.lean) | Compactness, covering at every height, local finiteness, almost-everywhere uniqueness, all occurrence-indexed refinements, volume and the fundamental domain. |
| [theorem_A_haar](../Foundations/Substitutions/AdelicSadic/Conclusion.lean) | Intrinsic Haar form, ordinary relative frontier of each subtile, rank tiling and measure-disjoint exchange. |
| [theorem_B](../Foundations/Substitutions/AdelicSadic/TheoremB.lean) | Minimal and aperiodic two-sided shift, unique invariant probability, continuous factor with a continuous subtile lift, measurable conjugacy, pure discrete spectrum of the actual shift on complex L², natural coding and bounded remainders. |
| [exact_prime_readback](../Foundations/Substitutions/AdelicSadic/PrimeReadback.lean) | The exact equivalence between finite residue equality and simultaneous tests using the project's FiniteAdelicCarrier implementation. |
| [SadicGeomContext.uniform_precision](../Foundations/Substitutions/AdelicSadic/Approximation.lean) | Two-sided prefix approximation at any real tolerance and exact residue depth, uniformly over all directives. |

The almost-everywhere assertions in A use one exceptional set for all heights. The bounded-remainder estimate in B holds for Haar-almost every starting phase, simultaneously for every letter, integer starting time and block length. Symbolic discrepancy is uniform on all allowed words. Coding at boundary points uses membership in closed pieces. Uniqueness of itinerary is asserted almost everywhere.

## Proof map

1. `CommonPower`, `LatticeClosure` and `Uniform` apply the project's lattice no-trap theorem to every product. The overlap pool is derived by contraction and lattice bounds.
2. `MatrixCompletion`, `InternalAction`, `InternalHaar` and `AdelicVolume` establish exact residue, division and Haar laws. `ContactLift` uses those residues to recover integer parents of overlaps.
3. `ContactDecay` contracts the sum of double-cover measures weighted by physical overlap length. `Mean`, `Sizes` and `Volumes` obtain the Perron formula and measure-disjoint set equations.
4. `Exchange` and `Fundamental` construct the rank-zero domain. `Translation` and `PhaseLaw` give the compact rotation and the almost-everywhere single label.
5. `Complexity`, `Records`, `Marked`, `Minimal` and `Separation` prove the reverse coding direction using a residue count. `Factor`, `Conjugacy`, `UniqueMeasure`, `Spectrum` and `Remainder` give the dynamical conclusions.

## Build

Use the included Lean toolchain and Mathlib v4.33.0. In a fresh extraction, fetch the pinned dependencies with `lake update` and obtain the Mathlib cache with `lake exe cache get`. Then run

```sh
bash scripts/build_adelic_sadic.sh
```

The script builds the public import and runs the declaration audit. The archive contains project sources, a standalone Lake configuration, the toolchain pin, the proof note and the audit. It excludes compiled objects, Mathlib sources, other research projects and the private manuscript. The construction uses classical mathematics in Lean. The finite residue interface supports exact arithmetic.
