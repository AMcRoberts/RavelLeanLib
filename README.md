# RavelLeanLib

Lean 4 proofs in number theory and substitution dynamics. The library covers Hecke operators in every rank, arithmetic reconstruction for abelian surfaces, finite survival, and the geometry and spectra of substitution tilings.

[Latest release](https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.5.0) · [All standalone proofs](#standalone-proofs) · [Verification](#verify-the-lean-release) · [Bibliography](BIBLIOGRAPHY.md) · [About the project](#about-the-project)

## GLₙ Hecke Eigenfunctions Realize Arbitrary Unramified Euler Data

**[Read the 35-page paper](docs/HeckeProfiles.pdf)** · [LaTeX PDF](docs/HeckeProfiles-LaTeX.pdf) · [TeX](docs/HeckeProfiles.tex) · [Typst](docs/HeckeProfiles.typ) · [BibTeX](docs/HeckeProfiles.bib) · [Indexes and checks](docs/HeckeProfiles/)

**[Download LanglandsMonolith.lean](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean)** · Lean 4.33.0 · 738 embedded sections · one Mathlib import

Choose a monic polynomial of degree $n$ with complex coefficients and nonzero constant term at each prime outside a finite set. Ravel constructs one normalized, nowhere-zero function on the finite adelic group $\mathrm{GL}_n(\mathbb A_{\mathbb Q,f})$ that satisfies the fundamental unramified Hecke equations at all those primes simultaneously.

For a residue field of size $q_v$, the eigenvalue of the $j$th operator is

$$
\lambda_{v,j}=q_v^{-\binom{j}{2}}(-1)^j [X^{n-j}]P_v(X).
$$

The exponent comes from counting the free entries of triangular coset representatives. The [general theorem](Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L573) proves every clause of the project’s [GLnAutomorphic predicate](Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L731). The same construction applies to direct sums, tensor products, duals and exterior powers of the polynomial data.

| Follow the argument | Paper | Lean entry point |
| --- | --- | --- |
| Triangular decomposition and the spherical vector | pp. 2–3 | [iwasawaGL](Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Hecke.lean#L1412) · [phiGL_hecke_eigen](Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Hecke.lean#L1617) |
| Coset counts and the local eigenvalue formula | pp. 4–5 | [glHecke_eigen](Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Cosets.lean#L3148) · [exists_glHecke_eigen_of_poly](Foundations/NumberTheory/AbelianSurfaces/LocalHecke/Cosets.lean#L3298) |
| One-step residue descent and finite survival | pp. 6–9 | [one_step](Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceExactReadings.lean#L200) · [all_survival](Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceThread.lean#L41) |
| Symplectic sheets and Archimedean descent | pp. 10–17 | [marked_extension](Foundations/NumberTheory/AbelianSurfaces/ATG/OrbitAssembly.lean#L139) · [surface guide](docs/SurfaceSheetReadings.md) |
| The degree-four example and four polynomial operations | pp. 18–19 | [unconditional_surface_gl4_lift](Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L882) · [operations](Foundations/NumberTheory/AbelianSurfaces/PointCounts/GlobalGLnModularity.lean#L753) |
| Pisot geometry, indexed paths and the analytic rank criterion | pp. 20–31 | [indexed_rank](Foundations/NumberTheory/AbelianSurfaces/ATG/Hecke.lean#L50) · [TwoTests](Foundations/NumberTheory/AbelianSurfaces/ATG/Rank.lean#L173) |

**Comparison with the independent GLₙ challenge.** Page 32 derives the change of normalization between the two unramified Hecke formulas. It also distinguishes the project’s finite-adelic GLₙ profile and its Archimedean GSp₄ construction from the two-way representation matching in the [constantterm/gln comparator](https://math.mit.edu/~drew/gln/). The release audit checks Ravel’s declarations.

## Abelian surfaces and Archimedean descent

At a good place, count points on a model over the residue field and its quadratic extension. These numbers determine a quartic of the prescribed reciprocal shape. For example, $q=5$, $N_1=25$ and $N_2=1225$ give $P(X)=(X^2-X+5)^2$. The middle eigenvalue is $11/5$ for GL₄ and $29/25$ for GSp₄. Both recover the same middle polynomial coefficient, 11.

The [surface theorem](Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean#L707) constructs a pointed model, compatible residue readings and a weight-(2, 2) section on symplectic frames. A rational scalar $r$ contributes $r^2$ at the real frame and $r^{-2}$ at the finite argument. The factors cancel. This makes the value independent of the presentation at the mark. The section satisfies all three Hecke equations and yields a simple quotient of its cyclic module.

The GL₄ construction uses the model and the exceptional set from that theorem. The separate [analytic-section criterion](Foundations/NumberTheory/AbelianSurfaces/ATG/Rank.lean#L179) asks whether one finite family of analytic columns and one marked evaluation pass all the specified tests at a fixed level. See [the arithmetic guide](docs/AbelianSurfaces.md) for computational examples.

## Standalone proofs

Each release link downloads an individual Lean file. Use the [release history](https://github.com/AMcRoberts/RavelLeanLib/releases) to locate the matching toolchain and dependencies.

| Subject | Download | Guide |
| --- | --- | --- |
| GLₙ Hecke profiles and the GL₄ specialization · v0.5.0 | [LanglandsMonolith.lean](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean) | [Paper and source guide](docs/HeckeProfiles/) |
| Abelian surfaces · v0.4.0 | [SurfaceModularityMonolith.lean](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.4.0/SurfaceModularityMonolith.lean) | [Marked frames](docs/SurfaceSheetReadings.md) |
| Non-unit common-matrix S-adic systems · v0.3.0 | [AdelicSadicMonolith.lean](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.3.0/AdelicSadicMonolith.lean) | [Proof note](docs/AdelicSadic.pdf) · [Source](docs/AdelicSadic.tex) |
| Common-matrix S-adic systems · v0.2.0 | [McRoberts–Rust](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.2.0/McRobertsRustMonolith.lean) · [Best–Peres–Rust](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.2.0/BestPeresRustMonolith.lean) | [S-adic guide](docs/AdelicSadic.md) |
| Original Pisot theorem · v0.1.1 | [PisotMonolith.lean](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.1.1/PisotMonolith.lean) | [Proof outline](#the-original-pisot-proof) |
| Finite compatibilist survival | [Standalone Lean file](research/FiniteCompatibilistSurvival.lean) | [Finite survival](#finite-survival) |
| General substitution and cellular automaton results | [CoreMonolith.v9.lean](research/core-monolith/CoreMonolith.v9.lean) | [Core v9](#core-monolith-v9) |
| Face Oracle and receiver | [OracleMonolith.lean](research/oracle-monolith/OracleMonolith.lean) | [Run the example](docs/FaceOracle.md) |

## Verify the Lean release

With [Elan](https://github.com/leanprover/elan), Git and curl installed, check the published v0.5.0 file in its pinned workspace.

```bash
git clone --branch v0.5.0 --depth 1 https://github.com/AMcRoberts/RavelLeanLib.git ravel-v0.5.0
cd ravel-v0.5.0
lake exe cache get
curl -fLO https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean
lake env lean -j 5 -DautoImplicit=false LanglandsMonolith.lean
```

The [release record](https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.5.0) reports 346 audited declarations. The [twelve closing axiom queries](docs/HeckeProfiles/Axioms.txt) report only `propext`, `Classical.choice` and `Quot.sound`. The [paper verifier on main](docs/HeckeProfiles/) separately checks the source fingerprint, declaration indexes and worked examples. The paper and its verifier were added after the release tag.

For a modular build use [build_langlands.sh](scripts/build_langlands.sh). For single-file assembly see [langlands_monolith.sh](scripts/langlands_monolith.sh). The [v0.4.0 surface release](https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.4.0) records the earlier 282-theorem audit and its 737-module monolith.

## Finite survival

A finite history survives if it is the projection of a compatible thread through every later level. [Finite compatibilist survival](Foundations/Logic/FiniteSurvival.lean#L334) identifies the surviving states at each fixed level with the eventual image of later levels. It also proves finite-horizon determinacy and factorization of observations. [Complete survival](Foundations/Logic/FiniteSurvivalComplete.lean#L25) covers systems with an empty level.

In the surface calculation, one more precision step fixes the current residue even when the scaling denominator has no inverse. In the GLₙ construction, the eigenvalues prescribe the value of every finite word directly. The [changing-level example](Foundations/Logic/FiniteSurvival.lean#L291) explains why uniqueness of a thread alone does not make its successive readings constant.

## Substitution dynamics and the Face Oracle

Start with [general tilings and the carrier principle](#tiling-and-the-linear-carrier-principle-for-finite-substitutions), [physical and symbolic spectra](#physical-translation-and-the-symbolic-shift), [the spectral machine](#spectral-machine-results), or [the original Pisot argument](#the-original-pisot-proof).

The [Face Oracle](docs/FaceOracle.md) tracks indexed occurrences and exact transport on chronological substitution histories. The [adelic](docs/AdelicFaceOracle.md) and [scalar](docs/ScalarFaceOracle.md) guides cover related readings. The [Wilson hierarchy](#wilson-hierarchy) describes the remaining mathematical requirements for the separate Yang–Mills application.

## Tiling and the Linear Carrier Principle for finite substitutions

The [core monolith](research/core-monolith/CoreMonolith.v9.lean) starts from a substitution on a finite alphabet. Its general tiling and carrier theorems require neither the Pisot property nor irreducibility.

**Substitution and cellular automaton equivalence.** Begin with [substitution_theorem](research/core-monolith/CoreMonolith.v9.lean#L132255). For any finite chronological block of directives, [ca_equivalence](research/core-monolith/CoreMonolith.v9.lean#L142517) identifies its repeated CA histories with the compiled Oracle. Forgetting the occurrence paths gives exactly the iterated substitution words in order. The columns are the corresponding incidence powers. The general theorem supplies the bijection of indexed slots and their full rank at each depth.

[Here is the single-rule theorem for every finite substitution](research/core-monolith/CoreMonolith.v9.lean#L142545), including erasing and reducible rules. Unbounded CA column totals are equivalent both to tiling existence and to invariant flow existence for each positive length assignment. [The complete field equality](research/core-monolith/CoreMonolith.v9.lean#L142250) holds for any seed predicate. [Comparison with the unfolded boundary scan](research/core-monolith/CoreMonolith.v9.lean#L142256) uses a closed seed.

**Every positive choice of tile lengths.** The language admits a two-sided tiling exactly when the lengths of the substituted words are unbounded. This same test decides whether the physical translation flow admits an invariant probability measure. See [all_positive_placements](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L102).

**The singular case tiles.** For an expanding substitution length system, [every_trapped_overlap](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L212) starts with any realized overlap in any trap. Its two actual letters, prefix addresses and return displacement determine the entire overlap window. At every depth, every point in the inflated half-open window has exactly one covering descendant on each sheet. The two tiles are distinct. Each belongs to exactly one sheet, and the column matrix has rank two.

[Every sheet](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L172) also gives a legal two-sided tiling of the line at its own seam. For every real point, its unique tile's label and both endpoints are recovered on that sheet after recentering at all sufficiently large return depths. [Every descendant of a persistent tile](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L200) retains the critical tiling conclusion on the original closed chain.

**The level-wise carrier principle.** On a refinement tree with the exact width partition and a continuation at every admissible history, singularity of every level means one initial representative retains its full width through every legal history. Its integral descendant populations form a closed noncoincident family. See [level_carrier_principle](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L261) and the [finite-state cutoff](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L275).

**Physical spectrum.** [regular_tiling_spectrum](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L109) derives pure point spectrum for the regular case under primitivity and finiteness of realized overlaps. [pisot_tiling_from_carrier](Foundations/Substitutions/Dynamics/CoreTheorems.lean#L121) derives that conclusion for invertible Pisot substitutions on nonempty alphabets. Lean derives trap exclusion from the length-kernel carrier principle, then proves the spectral conclusion for the physical translation action on `L²`.

## Native mass gap on the shared histories

The [packet mass theorem](Foundations/Substitutions/Model/PisotMassGap.lean) concerns the finite substitution model. Page 25 of the [paper](docs/HeckeProfiles.pdf) gives the normalized transition, ground energy and speed used in this definition.

For any finite complete overlap packet with unmatched states, [indexed_gap](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L1153) gives an exact test for positive ground mass. At some common depth every starting state must have lost some unmatched width to coincidence, and some actual unmatched child must change the offset. Equivalently the unmatched count polynomial must be nonzero at the expansion factor and that motion must occur. [edge_transport](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L1120) reads the offset from the two indexed prefixes.

[Persistent saturation](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L1181) means one starting state retains full survival at every depth. This forces zero ground mass. When an offset changes, [first_mass](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L1162) still gives the least strictly positive mass and proves exactly when it equals the ground mass. These assertions concern the finite overlap Hamiltonian. They impose no unit or invertibility condition.

## Physical translation and the symbolic shift

**Blind construction of the length sets.** Given the image arities, the coefficient box and the polynomial coefficients, [box_lengths](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L656) computes the exact family of sets compatible with the image equations. It uses the trap constructor's integral multiplication by β. Neither a source word nor an incidence matrix is input. The same assignment works at every depth, and [assembly_read](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L665) connects its prefixes to the clock calculation. The box specifies the finite search domain. The spectral tests below work independently of how the lengths were obtained.

**A spectral conclusion for each singular sheet.** [singular_sheet_spectrum](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L706) gives an invariant probability supported on the orbit closure of the very same seam tiling. For every invariant probability on any physical hull, the indicator that an edge lies in a short open interval has [zero autocorrelation on a full interval of times](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L243). It is nonzero in L² and [cannot equal a finite sum of eigenfunctions](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L320). A limit of such sums is still possible.

**Actual eigenfrequencies.** For every real r for which r times every tile width is integral, the [edge phase](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L114) gives a continuous eigenfunction of the flow, nonzero in L². Distinct such frequencies are [orthogonal](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L133). The same formula gives [all integer frequencies](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L683) for signed integral displacements. Additional eigenfrequencies can occur.

**Symbolic spectrum.** For each invariant probability, [symbol_identification](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L586) proves that the letter at the origin is a finite sum of eigenfunctions exactly when one positive period works almost everywhere. In that case every L² observable is a finite sum. The proof uses a repeated block in a finite alphabet and propagates its equality through the spectral recurrence.

**One history for every substitution and every signed length assignment.** The trap constructor already records prefixes before choosing a clock. At each depth [blind_exact](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L480) characterizes the finite set of paired differences using one source assignment for both prefixes. For integer lengths, [integral_exact](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L507) proves both directions of the resulting value set. Each [ordered child cut](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L401) retains its parent prefix and its position inside the parent.

At any physical time, [clock_reading](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L987) uses a single integer vector. Summing its entries gives the shift index. Weighting by signed lengths gives directed displacement. Weighting by absolute lengths gives the boundary time relative to the starting boundary. The word and the offset recover the physical tiling.

**What survives a change of clock.** A [pointwise symbolic mode extends](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L997) exactly when its one-step phase matches the physical phase at each tile width occurring on its nonzero support in the hull. For measured observations, [phase_pair](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L892) tests individual modes and [discrete_pair](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L902) tests membership in the closed span of eigenfunctions. The [two spectrum criteria](Foundations/Substitutions/SpectralBridge/SharedHistory.lean#L911) apply independently to translation and shift. Each requires finite covers of every observation's orbit in L² at every precision for every invariant probability. Neither criterion requires a common width, a determinant condition or a bound on accumulated time differences.

For a signed displacement, the [directed endpoints](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1279) differ by that displacement and the interval has its absolute width. A negative unit runs from right to left. A zero-width letter cannot occupy a tile in a strictly increasing configuration. The [oriented placement theorem](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1317) tests nonemptiness using the letters that actually occur.

### When the two pure discrete spectrum predicates agree

The [comparison](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L983) uses the original two-sided legal word space and the physical quotient of labelled tilings. Each spectrum predicate requires that the eigenfunctions span a dense subspace of complex L² for every invariant probability measure. The [placement test](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1291) handles existence separately, including empty hulls.

* [Every substitution at any common positive width](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1052) has equivalent physical and symbolic pure discrete spectrum. [Signed units](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1322) allow both orientations on a single tiling. These statements impose no matrix hypothesis.
* [Unequal widths](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1042) work when elapsed time minus a common linear rate is bounded above along each two-sided legal word. Lean constructs the measurable change of time coordinates from the supremum of the discrepancies. [Finitely many differences](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1437) between durations of blocks with the same number of letters, taken together across all depths, suffice. [Finiteness at each fixed depth](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1088) holds unconditionally and is a separate statement.
* [Every positive placement](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1225) works when the substitution has a Pisot characteristic polynomial and a positive eigenlength system. The proof derives the time correction even for singular incidence matrices. The [three-way theorem](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L1231) proves trap freedom, pure discrete physical spectrum and pure discrete shift spectrum equivalent in the invertible Pisot case at its eigenlengths. The reverse implication to trap freedom uses independently proved trap exclusion in this class.

For common width the proof [reads back every invariant shift probability](Foundations/Substitutions/SpectralBridge/PhysicalSymbolic.lean#L902) after spreading it over the interval. In the other direction the integer action transports the word and fixes the relative position. Continuous observables of both coordinates recover the full translation spectrum. The argument uses no assumption of unique ergodicity or outside suspension theorem.

## Spectral machine results

The project’s October classification run covers 13,368 selected two-, three- and four-letter substitutions. Replay on one representative of each of the 1,054 classes under letter relabeling reproduced every verdict. The [machine](Foundations/Substitutions/Dynamics/SubstitutionSpectralMachine.lean#L3750) also reconstructs the substitution and seed for each completed representative.

| Spectrum reported by the machine | Rows | Relabeling classes |
| --- | ---: | ---: |
| Pure point | 6,564 | 506 |
| Zero-frequency atom and singular continuous part | 6,036 | 469 |
| Pure point and singular continuous parts, tagged NC | 720 | 75 |
| Pure point and absolutely continuous parts | 48 | 4 |

The NC group includes 524 constant-length rows, 52 unequal-length integer-expansion rows and 144 irrational Pisot rows. These are computational results for the selected inputs. The reconstruction check concerns the input data. Lean's spectral conclusions and their hypotheses are stated separately above.

## Core monolith v9

The [standalone Lean file](research/core-monolith/CoreMonolith.v9.lean) also includes the [indexed Hecke construction](Foundations/NumberTheory/AbelianSurfaces/ATG/Reflection.lean). [One finite set of times](Foundations/Substitutions/SpectralBridge/SpectralIdentification.lean#L812) detects all eigenlines in any fixed finite-dimensional space of observations. The space need not be invariant. [identify_marked](Foundations/NumberTheory/AbelianSurfaces/ATG/Identification.lean#L15) gives the corresponding finite selection of Hecke operators. [surface_pigeonhole](Foundations/NumberTheory/AbelianSurfaces/ATG/Identification.lean#L37) produces a single analytic eigensection if one finite-dimensional analytic space supplies a nonzero solution on every finite set of operators. This is the analytic criterion. The [marked-frame construction](docs/SurfaceSheetReadings.md) establishes the algebraic section by orbit transport. Pages 27–31 of the [paper](docs/HeckeProfiles.pdf) explain how the analytic criterion differs.

With the pinned Lean toolchain and Mathlib cache available, check the v9 artifact from the repository root. Its [source manifest](research/core-monolith/CoreMonolith.v9.sources.sha256) records the module versions used at assembly time.

```sh
(cd research/core-monolith && sha256sum --check CoreMonolith.v9.lean.sha256)
lake env lean -DautoImplicit=false research/core-monolith/CoreMonolith.v9.lean
```

The general CA equivalence is independent of the spectral specialization. For invertible Pisot substitutions, [the D+1 mode sum](research/core-monolith/CoreMonolith.v9.lean#L142763) recovers the exact cut. [Physical locality](research/core-monolith/CoreMonolith.v9.lean#L148126) uses the native mass-shell measure. The [Wilson hierarchy](#wilson-hierarchy) tracks the additional requirements for joint existence.

To check the development as separate modules, build the entry points.

```sh
lake build Foundations.NumberTheory.AbelianSurfaces.ATG.Identification
lake build Foundations.Substitutions.Evolution.SubstitutionCA
lake build Foundations.Substitutions.Dynamics.PisotExactGap
lake build Foundations.Substitutions.YangMills.PisotCovariance
lake build Foundations.Substitutions.YangMills.PisotOperators
```

The [generator](research/core-monolith/build.sh) assembles the modules in dependency order. Run `bash research/core-monolith/build.sh local` to make a separate copy under a new version name.

## Wilson hierarchy

**Research status.** The unconditional Yang–Mills joint existence statement remains open. The packet mass theorem and the finite Oracle example do not establish absolute Wilson UV calibration.

The [Wilson bridge](Foundations/Substitutions/WilsonTick/RavelCloverNativeJointExistence.md) uses the ATG level geometry directly on unpaid marks. The number of singular capacities ending at a cut gives the live population. The [real-time spectrum](Foundations/Substitutions/WilsonTick/RavelCloverNativeATGSpectrum.lean) identifies the trace sector’s energy lines with atoms of its spectral measure. The hierarchy construction remains conditional on word control, finite cumulative price and spacetime realization.

The [record-level proof](Foundations/Substitutions/WilsonTick/RavelCloverNativeATGRecord.lean) constructs the translated two-point sector before reconstruction. Check it with `lake build Foundations.Substitutions.WilsonTick.RavelCloverNativeATGRecord`.

## Common-matrix S-adic systems · v0.3.0

[Standalone Lean proof](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.3.0/AdelicSadicMonolith.lean) · [Proof note (PDF)](docs/AdelicSadic.pdf) · [Theorem guide](docs/AdelicSadic.md) · [Earlier S-adic release](https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.2.0)

**Dan Rust** asked whether the common-matrix theorems extend to non-unimodular substitutions. For every directive sequence over a finite nonempty family sharing an irreducible Pisot incidence matrix on at least two letters, the extension proves an almost-everywhere tiling theorem and pure discrete spectrum for the two-sided shift. The internal space records both real positions and the compatible residues modulo every power of the incidence matrix. When the determinant is ±1, every residue group is trivial. The [uniform coincidence theorem](Foundations/Substitutions/AdelicSadic/Uniform.lean#L150) uses one finite overlap pool for all sufficiently long directive blocks.

The [bibliography](BIBLIOGRAPHY.md) credits the original manuscript. Run `bash scripts/adelic_sadic_monolith.sh` to generate and check the single file, or `bash scripts/build_adelic_sadic.sh` to build the modules and audit their theorems.

## The original Pisot proof monolith

Andrew Best and Yuval Peres supplied the transposed-letter and lattice-path cancellation argument. The [bibliography](BIBLIOGRAPHY.md) identifies their preprint and the work of Barge, Štimac and Williams on the spectral conclusion.

[Download `PisotMonolith.lean`](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.1.1/PisotMonolith.lean) from GitHub Releases. It contains the project proof as one Lean file and imports only Mathlib. In a Lake workspace with Lean 4.33.0 and the pinned Mathlib, check it with `lake env lean -j 2 /path/to/PisotMonolith.lean`. The [single-file generator](scripts/PisotSingleFile.lean) rebuilds it from the recorded proof import closure.

You’ll need Git, Bash, and Lean with Lake. With [Elan](https://github.com/leanprover/elan) installed, the `lean-toolchain` file selects Lean 4.33.0. The first build downloads the pinned Mathlib dependencies unless you supply an existing package cache. Run the [proof-only build](scripts/pisot_monolith.sh) from the repository root.

```bash
git clone https://github.com/AMcRoberts/RavelLeanLib.git
cd RavelLeanLib
scripts/pisot_monolith.sh
```

The script builds the exact transitive import closure of [PisotTheorem.lean](Foundations/Substitutions/Dynamics/PisotTheorem.lean) in a separate Lake package. The generated entry point is `.lake/pisot-monolith/bundle/PisotProof.lean`. The build checks the recorded import graph against the compiled modules, type-checks the public statements in [PisotAudit.lean](scripts/PisotAudit.lean), prints their axioms, and runs Lean's independent checker on the root module. The public theorems use `propext`, `Classical.choice`, and `Quot.sound`.

The central theorem brings the statements and their equivalences together.

```lean
import PisotProof

open PisotSpec

example :
    NeverHalts ∧ LinearCarrierPrinciple ∧ PisotConjectureTrap ∧
      (NeverHalts ↔ LinearCarrierPrinciple) ∧
      (LinearCarrierPrinciple ↔ PisotConjectureTrap) :=
  main_theorem
```

| Result | Lean source |
| --- | --- |
| The automaton decodes and checks finite certificates of realized noncoincident traps. The proof shows it rejects every input. | [PisotMachine.lean](Foundations/Substitutions/Dynamics/PisotMachine.lean) · [PisotComplete.lean](Foundations/Substitutions/Dynamics/PisotComplete.lean) |
| The Linear Carrier Principle says that conservation of information in a realized Pisot overlap trap requires a linear carrier. The theorem guarantees a nonzero integer vector in the kernel of the tile-length map. | [PisotCarrier.lean](Foundations/Substitutions/Dynamics/PisotCarrier.lean) · [LinearCarrier.lean](Foundations/Substitutions/Dynamics/LinearCarrier.lean) |
| Nonhalting, the Linear Carrier Principle, and the Pisot conjecture in its realized-trap formulation are equivalent. | [ConjectureEquivalents.lean](Foundations/Substitutions/Dynamics/ConjectureEquivalents.lean) |
| At the natural Perron lengths, the translation flow on the actual legal tiling space admits an invariant probability measure and has pure point spectrum for every such measure. | [PisotResolution.lean](Foundations/Substitutions/Dynamics/PisotResolution.lean) · [PisotSpectrum.lean](Foundations/Substitutions/SpectralBridge/PisotSpectrum.lean) |

## The original Pisot proof

A realized overlap comes from two tile occurrences placed using a genuine same-letter return. A trap is a finite collection of overlaps that contains a realized seed, is closed under substitution descendants, and contains no coincidence.

1. **Keep the real occurrences and their coordinates.** Integer prefix counts retain the return witness through inflation. The physical length and contracting conjugate coordinates bound the realized overlap population. [NativeWordRealization.lean](Foundations/Substitutions/Dynamics/NativeWordRealization.lean) · [OverlapCoincidence.lean](Foundations/Substitutions/Dynamics/OverlapCoincidence.lean)
2. **Find long comparisons with matching endpoints.** In a maximal family of placed tiles that avoid labelled coincidence, only finitely many normalized configurations can occur. Repeated configurations give long signed tile chains with zero boundary. Maximality gives a matched descendant at bounded depth and hence geometric decay of the unmatched proportion in these comparisons. [ResetBranching.lean](Foundations/Substitutions/Dynamics/ResetBranching.lean) · [LongLoops.lean](Foundations/Substitutions/Dynamics/LongLoops.lean) · [UnmatchedDecay.lean](Foundations/Substitutions/Dynamics/UnmatchedDecay.lean)
3. **Use the moments of those chains.** Their signed-area calculation separates bounded endpoint terms from a term proportional to the length of the comparison. Irreducibility makes the repeated displacement cyclic under the incidence action. The resulting moment argument and saturation of the slow chains show that every closed chain has sub-Perron growth in coefficient norm. [RecurrentLoops.lean](Foundations/Substitutions/Dynamics/RecurrentLoops.lean) · [TileChains.lean](Foundations/Substitutions/Dynamics/TileChains.lean) · [SlowSpan.lean](Foundations/Substitutions/Dynamics/SlowSpan.lean) · [NoRealTrap.lean](Foundations/Substitutions/Dynamics/NoRealTrap.lean)
4. **Apply the estimate to the original return.** The balanced words `Wy` and `yW`, built from the same source word and its return block, put the prescribed overlap in a closed chain. A trap would force unmatched coefficients of order `β^k` under inflation, contradicting the slow-chain estimate. [NoRealTrap.lean](Foundations/Substitutions/Dynamics/NoRealTrap.lean)
5. **Get the spectral conclusion.** Finiteness of the exact overlap graph gives a uniform coincidence depth. Whole legal patches then have geometric decay of unmatched width under inflation. The physical tiling flow has enough almost-periodic local observables to obtain a dense span of translation eigenfunctions in `L²`. [LegalPatchCoincidence.lean](Foundations/Substitutions/Dynamics/LegalPatchCoincidence.lean) · [PisotMismatch.lean](Foundations/Substitutions/SpectralBridge/PisotMismatch.lean) · [CompactOrbits.lean](Foundations/Substitutions/SpectralBridge/CompactOrbits.lean)

The no-trap proof also gives the Linear Carrier Principle. For a nonsingular incidence matrix with Pisot characteristic polynomial the proof rules out the trap. For a singular incidence matrix a nonzero integer kernel vector has length zero by the left Perron eigenvector equation. This establishes existence of a carrier in the length kernel. In the reverse direction, irreducibility makes the length map injective on integer vectors, so the carrier required by the principle would contradict irreducibility.

## Repository layout

| Path | What to look for |
| --- | --- |
| [Foundations/NumberTheory/AbelianSurfaces/](Foundations/NumberTheory/AbelianSurfaces) | Local Hecke algebras, compatible point counts, marked-frame descent and the arbitrary-rank theorem. |
| [Foundations/Logic/](Foundations/Logic) | Finite inverse systems, survival and observation theorems. |
| [docs/](docs) | Mathematical guides, papers, indexes and executable examples. |
| [Foundations/Substitutions/Dynamics/](Foundations/Substitutions/Dynamics) | Substitution words and ordered return histories, the exact overlap graph, the certificate automaton, and the argument ruling out traps. Start with `PisotTheorem.lean` and `PisotResolution.lean`. |
| [Foundations/Substitutions/SpectralBridge/](Foundations/Substitutions/SpectralBridge) | The passage from patch coincidence to a translation-invariant probability measure and pure point spectrum of the physical tiling flow. |
| [Foundations/](Foundations) | The underlying Lean library, including exact field arithmetic and root isolation, Perron data, finite-place and adelic coordinates, and Rauzy tiling geometry. |
| [Implementation/Substitutions/](Implementation/Substitutions) | The [Face Oracle](docs/FaceOracle.md), receiver and Parry substitution implementation, including [worked examples](Implementation/Substitutions/WorkedExamples.lean) and [stored witnesses that Lean rechecks](Implementation/Substitutions/WorkedExamples_Cached.lean). |
| [scripts/](scripts) | The proof-only build, recorded import closures, theorem and axiom audits, and the import-closure test. |

## Verification and review

The [bibliography](BIBLIOGRAPHY.md) and [paper](docs/HeckeProfiles.pdf) distinguish mathematical inputs from independent developments and historical influences.

- **Arithmetic.** Boyang Hu’s Galois and Faltings framework motivated the reconstruction question. The paper credits Satake and Casselman for the spherical theory and compares Ravel’s independent finite-rank argument with OpenAI’s arithmetic tensor geometry work.
- **Dynamics.** The foundations draw on Barge, Sadun and collaborators, Solomyak, Akiyama and Lee, Kwapisz, Minervino and Thuswaldner. Anzai and Kin supplied the skew-product precedent. Carton, Sudbery and Yassawi’s torus map inspired the approach to modularity.
- **Formalization.** The standalone files build on Lean and Mathlib. See the [axiom transcript](docs/HeckeProfiles/Axioms.txt) and [declaration index](docs/HeckeProfiles/Declarations.tsv) for the GLₙ paper.

### Options for the Pisot proof script

- `--packages DIR` reuses an existing cache of the pinned dependencies.
- `--kernel all` runs the independent checker on every project module in the selected import closure.
- `--no-build` generates the exact source bundle and import list without compiling.
- `--followup` builds the additional checked results in [PisotFollowupAudit.lean](scripts/PisotFollowupAudit.lean).

Run [the import-closure test](scripts/test_pisot_monolith.sh) to check that an unused file stays outside the monolith, new and missing imports are detected, and the order is reproducible.

Independent mathematical review and build reports are welcome in [GitHub Issues](https://github.com/AMcRoberts/RavelLeanLib/issues). For a proof question, include the Lean declaration or file. For a build issue, include the commit, command, Lean version, and first relevant error.

When citing the project, use *RavelLeanLib*, the release or commit you checked, and the theorem name. The [paper bibliography](docs/HeckeProfiles.bib) includes a software citation.

## License

RavelLeanLib is released under [the Unlicense](UNLICENSE).

## About the project

*The project author on the original Pisot campaign*

I started this as a learning exercise in applied AI. I chose the Pisot substitution conjecture as a demanding test of whether I could use AI to get from an open mathematical problem to a result a proof assistant could check. The project also yielded a proof of the Linear Carrier Principle for realized overlap traps in algebraic substitution systems.

I started in July and spent about $40 per month, mostly working with budget models. At the end I used Claude Opus 5.5 with Codex on Sol 6.2 supervising. I asked Codex to challenge Claude's claims and catch it when it changed the problem or dropped a line of attack prematurely. I often understood just enough to tell that an agent was starting to get distracted. If I did it again, I would put that layered supervision in place earlier and run more alternatives in parallel. I could not afford that approach this time.

The development notes record abandoned approaches, mistakes, and some strained connections to other subjects. I tried many ideas before one worked. I do not understand the entire proof myself. The checked Lean source gives a reader a starting point to work through it, including with an AI assistant.

For me, this is evidence of what I could accomplish with these tools and resources. With a modest budget it took months and a great deal of supervision. The result is a proof that others can inspect, build, and check independently.
