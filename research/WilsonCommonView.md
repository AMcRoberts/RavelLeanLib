# Wilson views on marked spin sheets

The Lean entry point is [common_view](WilsonCommonView.lean) in
`Foundations.Logic.Survival.ExactWilson.Modular`. Build the named target
`research.WilsonCommonView` in the Wilson workspace.

## The one shared history

[oracle_ym_wilson_realization](../Implementation/Substitutions/OracleRealization.lean)
uses the section returned by
[unconditional_surface_modularity](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceUnconditionalModularity.lean).
The theorem now exposes the equality of the whole marked finite profile
with `globalProfile`. It fixes one `Fine.forgetGrid` thread before any
choice of good place. Every sheet chart decodes to that thread.

The definitions of the [prior](../Foundations/Substitutions/WilsonTick/RavelWilsonPrior.lean),
[finite population](../Foundations/Substitutions/WilsonTick/RavelWilsonGrid.lean)
and [sheet encoding](../Foundations/Substitutions/WilsonTick/RavelWilsonSheets.lean)
live in Foundations. A row has nonzero coordinates only in the component
indexed by its own arity, mesh and volume. Reading that component recovers
the original row. The equality `onGrid_read` holds for every containing
prefix and every section depth.

`common_view` uses this same frame and normalized section
before choosing any mesh or volume order. At this frame the central law
gives the value $r^{-2}$ at a nonzero rational scalar $r$.
[MarkedSection.mesh_weight](../Foundations/Substitutions/WilsonTick/RavelWilsonSheets.lean) uses $r=(N+2)^{2d}$ to
obtain the entire mesh factor $(N+2)^{-4d}$. For reciprocal time
$1/(i+1)$ the scalar $(i+1)^4$ gives $(i+1)^{-8}$. The squared logarithm
in the UV weight remains the one in the challenge.

[SignedCapacity.commonDepth](WilsonSignedCapacity.lean) includes all
sites, grid indices and Hecke sheets admitted so far. At that depth or
any later one, `recover_all` recovers each individual entry of the
section. Summing the central Hecke sheets and dividing by the nonzero
reading on the all-place thread gives the same mesh factor. This holds
when the place, mesh, arity and volume all change.

The ATG carrier records the original signed readings and the threshold
at which each leaves the population. `recentered` identifies both terms
of the split with their original test weights. `mesh_readings` proves
the mesh and volume limits for every fixed clipping threshold. The
determinant gives the first threshold clearing a retained prefix. The
ordering required by `TableQuiet` asks for control of later meshes
after the threshold is fixed.

[WilsonTranslationProjection](WilsonTranslationProjection.lean) reads
the inverse lattice cardinality from the same section. For lattice side
length $L$ the central scalar $L^2$ gives $L^{-4}$. Averaging over
simultaneous translations of every insertion is an idempotent projection.
Subtracting this average from a test gives an exactly zero signed reading
for every grid, word and pointwise operation on its moment. This includes
the full, clipped and complementary readings. The translation average
itself still contributes.

[WilsonExitTotals](WilsonExitTotals.lean) groups the remaining signed
terms by the ceiling of the norm of the moment. The last group with
nonzero total gives the least clearing cutoff on that grid, including
any exact cancellation within a group. [WilsonGroupOrders](WilsonGroupOrders.lean)
computes both ordered limits for any fixed finite complex combination
of these groups. The constant mask selecting every group need not have
finite support across grids.

[WilsonGridFields](WilsonGridFields.lean) evaluates each finite prefix on
one space of sample vectors. The square roots of the prior weights form
a unit vacuum. One density operator accounts for the change of grid.
Each insertion carries one mesh factor. The ordered product has the
original signed Wilson reading as its normalized expectation. The
conjugate multiplier gives the adjoint. The lifted operator satisfies
the Hecke equations before taking the vacuum expectation.

## Finite correspondence

At cutoff $k$, the grid has $k+1$ rows. The index of a row specifies its
arity, mesh and volume. The row retains every token and site value. At a
good place $v$, the representative $b_{k,i}$ is the indexed spin shear
followed by the spin tower at depth $k+1$. These positions remain distinct
modulo the integral level by `indexed_integral`.

Write $P$ for the finite-adelic profile. The chosen encoding is
$y_i=P(b_{k,i})x_i$. Every factor is nonzero by
[profile_ne_zero](../Foundations/NumberTheory/AbelianSurfaces/PointCounts/SurfaceContinuity.lean).
The inverse divides each row by its own factor. Restriction from the next
cut drops the last row and multiplies the retained row by
$P(b_{k,i})/P(b_{k+1,i})$. Thus decoding commutes with restriction.

[wilson_equivalence](WilsonEquivalence.lean) proves full rank, bijectivity
on raw row arrays, and the equivalence of coherent histories. The
admissible sheet level is the image of the legal Wilson level. Its inverse
uses the indexed row values. Eigenvalues alone do not encode the Wilson
data. [row_hecke](WilsonViewConsumer.lean) proves all three good-place
eigenrelations for the left-translated profile multiplying each row.

The local Weierstrass coordinate change uses the shear entry of the same
representative. The marked model recovers the shear from the change of its
first coefficient divided by two. The discriminant and elliptic isomorphism
class stay fixed. This identifies the selected indices with these marked
equations and makes no assertion of a classification by elliptic curves.

## Finite clover readings

[FiniteRow](../Foundations/Substitutions/WilsonTick/RavelCloverNativePopulation.lean)
computes the Boltzmann partition, centering, axial pairs and signed products
from one weighted population. The identity `factor_word` moves the original
trace coefficient outside the finite product. Native clover insertions use
the amplitude computed from this population, including at zero scale.

At mesh $N$ the available odd addresses are $2j+1$ for
$1\le j\le\lfloor e^{-1}(N+2)/2\rfloor$. [UVCells](../Foundations/Substitutions/WilsonTick/RavelCloverNativeCells.lean)
uses the right endpoint of each cell for a nonnegative reading and the
left endpoint for a negative one. The right endpoint is capped at $e^{-1}$.
The reading keeps its original address even at an open edge.
`UVCells.realize` constructs a radius in that same cell above any strict
lower cut. This proves [envelope_eq_sSup](../Foundations/Substitutions/WilsonTick/RavelCloverNativeScale.lean)
while the normalization itself uses a finite maximum.

[Fine.finite_prefix](SurvivalReadings.lean) gives one population for all
rows of a retained prefix. The witness may change when the prefix grows.
The retained values stay fixed. [exit_saturation](WilsonCoincidence.lean)
reads either a marked maximum of one or a vanishing normalized row.
`finite_smear` uses one population for all labels and tests of a grid.
The construction in [SlotBalance](../Foundations/Substitutions/WilsonTick/RavelWilsonSlotBalance.lean)
cuts the common set of columns by one real or imaginary component at a
time. Opposite signs give an exact mixture on the zero slice. Any linear
test nonnegative on that slice extends by a multiple of the component
just eliminated. This preserves the sign law through every cut.
[The Wilson interface](../Foundations/Substitutions/WilsonTick/RavelWilsonSlotLaw.lean)
proves the initial sign law from the native measure and its support.
The finite survival theorem then extends compatible rows through every
prefix. The field samples and weights themselves can change.

[Activation.first_odd](../Foundations/Substitutions/WilsonTick/RavelCloverNativeActivation.lean)
uses one link test in four directions at every site. The product has
mean equal to the fourth power of the link mean raised to the number
of sites. Comparing this with a centered action test gives one coupling
cutoff for every volume. Strict reflection on three sites then gives a
positive clover reading at address three. The proof uses exact Wilson
integrals, order comparisons, and the existing reflection theorem.
[active_interval](../Foundations/Substitutions/WilsonTick/RavelCloverNativeParity.lean)
extends positivity to every axial separation from 2 through the lattice
period minus 2. A single mesh threshold works for every volume.
[WilsonActiveInterval](WilsonActiveInterval.lean) gives the unique positive
scale whose finite rational supremum is the target.
[WilsonMovingSection](WilsonMovingSection.lean) reads the selected continuum
axis at positive radii and identifies the reciprocal samples with the
diagonal on that record. The subsequent limit as the radius tends to
zero is a separate requirement.

## Real time and the consumer

[WilsonMeshSpectrum](WilsonMeshSpectrum.lean) takes the original and
spatially displaced reflected pairs on the same grids. Their signed
difference is formed before passing through the chosen orders. The
track indices $4n+1$ give samples at $4(n+1)$. Rescaling the energy
coordinate by four and undoing it after integer-time recovery identifies
the two measures uniquely. Their sum is the selected spectrum. The first
contains the spatially continuous component including its stationary
part. The second accounts for the omitted component. `scale_unique`
gives at most one positive calibration for these schedules.

## The physical Hilbert space

[WilsonMomentum](WilsonMomentum.lean) uses two independently chosen
time indices at each spatial displacement. The mixed readings determine
the matrix elements on a dense family of time states. Translated samples
then determine the full four-momentum measure of the projected source.
`refinement_read` proves that the two time measures, the momentum measure
and the set of admissible UV normalizations are unchanged under further
cofinal mesh and volume choices in the original order.

For the recovered momentum measure $\mu$, the spectral space uses
$\delta_0+\mu|_{\{0\}^c}$. [WilsonSpectralSpace](WilsonSpectralSpace.lean)
constructs a unique unitary from this scalar $L^2$ space onto the native
connected Hilbert space. The constant function goes to the vacuum plus
the source. Its projection at zero gives the vacuum. A test packet
restricted off zero maps to the native smeared vector. This unitary
intertwines every translation and every measurable momentum projection.
[WilsonOperatorSupport](WilsonOperatorSupport.lean) identifies precisely
which measurable cuts annihilate the whole representation. These results
do not supply the products of local field operators required by the
higher correlation functions.

[recover_axis](WilsonViewTrace.lean) recovers the positive-time reading
from the complete sequence of decoded reflected pairs. It uses the actual
nested Wilson mesh and volume limits. The sample times approach an interior
point of the right half-plane. The existing project uniqueness theorem
then identifies the entire continuation in that class. The argument uses
the spectral representation of the selected Wilson record. It does not
assign a continuum limit to an isolated finite array.

[WilsonSpatialKernel](WilsonSpatialKernel.lean) evaluates the displaced
two-point reading on the scheduled pairs from the joint measure. At
ordered placements the connected continuation subtracts precisely the
stationary atom before multiplying by the square of the label.

The arithmetic mark can index the Wilson probe on the native Hilbert
space. [ModularWilson](ModularWilson.lean) proves that this keeps the
vacuum, translation law, totality and joint continuity in the finite
position and the test motion. Reading the time dependence from a fixed
scalar function of the finite profile alone would give a countable range,
hence a constant on a connected interval for a continuous readout. The
resulting Wilson ultraviolet coefficient would be zero.

The profile's particular real-frame extension also fails continuity by
`profile_extension`. This is a statement about that explicit realization,
independent of other possible realizations of the same Hecke eigenvalues.

[properties_iff](WilsonViewConsumer.lean) expresses the challenge's
Wilson field in terms of the sheet history at all arities. The other
three fields of the challenge remain intact. Given a reconstructed
hierarchy, `sample_identification_iff` identifies its positive-time trace
from the decoded samples. The proof of `trace_test_from_view` also uses
centering and a positive calibration. Constructing such a hierarchy and
establishing the calibration and higher-word limits are still required for
unconditional joint existence.
