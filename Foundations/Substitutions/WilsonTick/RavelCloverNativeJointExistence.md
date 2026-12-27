# Wilson hierarchy from the ATG level carrier

[PCTransfer](RavelCloverNativePCTransfer.lean) selects the mesh, ordered volume
refinement, translated word space and temporal sector on one Wilson record.
The [record-level entry point](RavelCloverNativeATGRecord.lean)
`joint_from_record_data` starts with the selected record and uses ATG
before requesting a reconstructed hierarchy. The earlier `joint_from_atg`
and `joint_from_local_inputs` interfaces remain available.

## Before reconstruction

[ATGPayment](RavelCloverNativeATGPayment.lean) proves that a permanently
unpaid birth makes the first spectral moment finite. This bounds the
two-point reading uniformly at positive times, which forces the normalized
ultraviolet trace to tend to zero. Consequently, if the trace does not
tend to zero, each starting population clears at some finite depth.
`occupied_payment` supplies this conclusion from recurring occupied bands.
The forward construction combines clearance with summability of the
charges before exit. `ATGPreparation.calibrate` obtains calibration
from these two facts using the ATG payment theorem.

`record_sector` uses only the selected record, simplicity and a positive
slope. One vector at time zero generates the sampled two-point readings
at every spatial origin. `mixed_words` passes finite superpositions of
translated two-point probes to the limit on this same row. `placed_energy`
shows that passing to their closed span preserves precisely the point
energies of the selected measure.

The record-level implication still needs control of higher-word bands,
a normalized trace that does not tend to zero, summability of the
pre-exit costs and construction of a spacetime realization at the
derived scale. The supplied action is continuous in time and uses the
given spatial charts. The full field axioms are part of the remaining
realization requirement.

## The invariant tiling measure and packet mass

[`record_measure`](RavelCloverNativeATGRecord.lean) fixes the action and
translation on one Wilson record before any choice of substitution.
[`measure_for_all_substitutions`](RavelCloverNativeATGMeasure.lean#L298)
uses `IntrinsicTiling.flow_iff` directly. For every positive placement
the original finite test `hasTiling` decides existence of the invariant
tiling probability used here. `measured_wilson` preserves both alternatives
of `ExactWilson.wilson_exact_main` when lengths admit a common dilation.

For a section x over the tiling hull, transport through time t evaluates x
on the translated tiling and applies the selected Wilson time action to
its value. Invariance makes this transport isometric. Constant sections
recover the original Wilson time action and the original two-point
readings at every chart origin.

On a packet edge the time is the difference between the source and target
separations. `edge_index` computes it from the two actual child prefixes.
`intertwine` transports the original survival matrix, and `read_packet`
applies `native_tagged_gap` and `first_mass`. Each nonzero section supplies
an equality witness for the packet ground energy. A closed class carries
an exact fixed vector. These energy statements concern the packet
operator on sections. They do not establish a lower bound on the
support of the Wilson spectral measure or identify the invariant
tiling probability with the Wilson configuration law.

## One closure for the selected record

The entry points construct [`ATGClosure C`](RavelCloverNativePCTransfer.lean#L162)
and pass it to `joint_from_closures`. The record C fixes the mesh, volume
refinement, words and law. The closure keeps the paid starting cut,
translated action, positive scale and sampled hierarchy together.
`calibrated_unique` proves that a realization returned at any calibrated
scale for this row has the scale obtained from the ATG price.

In [the real-time proof](RavelCloverNativeATGSpectrum.lean),
`selected_gram` identifies the hierarchy's two-point function with the
scaled inner product at every spatial translate. `selected_boundary`
uses this action's temporal sector for the boundary limit.
`closure_spectrum` proves the hierarchy properties, identification,
moment and energy-line statements for the same closure.

## The capacity spectrum on the Wilson record

[ATGProjections](RavelCloverNativeATGProjections.lean) computes every
entry of the operator on the population present at a given starting cut.
A diagonal entry becomes one at its mark's first payment and stays one.
The only possible eigenvalues are zero and one. Successive increments
are pairwise orthogonal. Once a population clears, the increments sum
to the identity on that population. The nonvanishing signal in
`joint_from_record_data` supplies this clearance.

`total_exits` proves summability of the final-edge charges across all
cuts, including when some births persist. `previous_charges` reads the
earlier waiting charges from the same projection with different weights.
`interval_balance` gives the exact finite sum including the inventories
at both endpoints. The operator acts on Wilson birth indices. Its
eigenvalues describe payments, separately from the physical energy
spectrum of the trace sector.

## Native marks as the carrier population

[Waiting.ATG](RavelCloverNativeATG.lean) uses the original unpaid set
`Waiting.free`. For a starting cut k, a history of length r ends at k+r.
A mark has one child with its birth index until its first payment.
Payment transfers its entire width to the exit. A fresh mark enters
the next population without being counted as an inherited child.

* `inherited_eq` identifies the inherited count with the cardinality of
  the saturated population. `persistent_iff` uses the shared pigeonhole
  theorem to select one permanently unpaid birth at a fixed starting cut.
* `singular_cut` identifies exactly which levels ending at cut d have
  singular capacity. Their number is the number of live marks at d.
  `price_eq` gives equality of the weighted sum and the native cost
  at every finite horizon, including the contribution of new births.
* `grid_prefix` retains both the observed prefix and its price comparison
  on one ordered grid. `grid_iff` proves that bounded ATG price is equivalent
  to existence of a native first-passage budget, preserving the order of limits.
* `singular_moment` identifies persistence at some starting cut with
  integrability of the energy coordinate on the selected trace measure.
  `payment` keeps the separate summability requirement on waiting before
  exit. Eventual exit alone supplies no uniform waiting time.
* `spectral_price` identifies bounded cumulative price with a nonzero
  trace law and summability of the spectral excess.

[Real-time identification](RavelCloverNativeATGSpectrum.lean) applies
the v8 spectral theorem to the trace sector. At energy E the eigenvectors
are supported on the singleton {E}. A line occurs precisely when that
singleton has positive measure. One finite choice of times identifies
all eigenlines in any fixed finite-dimensional observation space.

## What remains for joint existence

`ATGInputs` requires control of the word bands in the mobile failure
branch, finite cumulative price for a suitable starting cut, and a
spacetime realization matching the samples of the selected row.
`ATGInputs.of_regular_depth` supplies the price from one regular depth
valid at every cut. The determinant formula itself allows variable depths.
No auxiliary target substitution, clock or allocation plan appears in
`joint_from_atg`. The [Wilson conditioner](RavelCloverNativeWilsonConditioner.md)
remains available for separate questions about allocations on finite grids.

## Transfer from the Pisot construction

[PhysicalWordRepointing](../Geometry/PhysicalWordRepointing.lean)
moves the mark while preserving the physical word.
[Repoint](RavelCloverNativeRepoint.lean) moves both members of a reflected
Wilson pair by one common spatial displacement before taking any limit.
The normalized inner product, the test for zero slack, and the decoded
inner product are invariant. For the physical probability this last
statement includes the boundary term.

[SpatialAction](RavelCloverNativeSpatialAction.lean) constructs the
isometric group action on the closed span of the normalized words.
[SpatialLift](RavelCloverNativeSpatialLift.lean) identifies the duplicate
time probes in this space by their inner products. This puts the full
temporal sector in the same space. The construction works for spatial
shifts supplied by the grid charts. It has not produced the full continuous
spacetime symmetry group.

[UnmatchedDecay](../Dynamics/UnmatchedDecay.lean) first traces unmatched
descendants back to their parents and then removes an owned descendant.
[Waiting](RavelCloverNativeWaiting.lean) proves the hereditary part and
bounds new arrivals by one per level. With width K, a retained fraction q
below one and a baseline b, the excess above max(1, b+K, K/(1−q)) obeys
the project's `BlockedScaleSystem`. This gives a sufficient local test
for the waiting budget. Proving the required erasure for the actual history
is still open. Failure of this sufficient test alone does not imply
divergence of the waiting cost.

[AnnulusControl](RavelCloverNativeAnnulusControl.lean) compares two finite
amplitude cutoffs on the same occurrences. Mesh quadrature supplies the
absolute variation bound for that interval, so the new route requires no
bound on absolute variation across the entire high tail. The remaining
estimates concern signed scalar tails and the sums within shrinking cells.

The three open inputs in this route are the local signed estimates for
pinned failures, an inherited block loss on the recorded law, and the
spacetime realization with the pure-phase estimates and sampled identities.
The earlier route through [WholeSource](RavelCloverNativeWholeSource.lean)
remains available.
Its theorem `full_selection` constructs the common history and the temporal
Hilbert sector. The theorem `joint_from_record` is an implication to
`YangMills.JointExistence`. The three fields of `OpenInputs` remain open.
The earlier [row construction](RavelCloverNativeJointExistence.lean)
is a dependency of this argument.

## Real time at different spatial origins

The spatially translated trace sector now has a real-time action. The
construction starts from the same row and action as `simultaneous_selection`.
[RealTime](RavelCloverNativeRealTime.lean) constructs multiplication by
exp(i t E) on the time spectral space. Its matrix elements at positive
imaginary displacements reproduce the tube integral. The limit against
Schwartz tests gives the time boundary with the original Fourier convention.

[CrossTime](RavelCloverNativeCrossTime.lean) moves a time shift between
opposite members of the same reflected Wilson pair, including distinct
spatial origins. A shift of two advances each odd address by exactly twice
the lattice denominator. [EvenEnergy](RavelCloverNativeEvenEnergy.lean)
pushes the spectral measure along E ↦ 2E to show that these even steps
separate all spectral vectors. [SpaceTime](RavelCloverNativeSpaceTime.lean)
then proves covariance for any finite superposition of translated vectors.

[TimeAction](RavelCloverNativeTimeAction.lean) extends the isometries by
density and constructs their inverses. `CrossTime.translations` and
`CrossTime.commute` give strong continuity in real time and commutation
with the supplied spatial shifts on the closed span. This does not provide
a continuous action of all spatial displacements or the general field
operators. The three inputs to `joint_from_local_inputs` remain open.

## Common input and order of limits

[CommonSource](RavelCloverNativeCommonSource.lean) and
[Integrated](RavelCloverNativeIntegrated.lean) choose one mesh before the
volume sequence is supplied. The input is an arbitrary countable family
of clover histories and the caller's table of responses. The observation
slots retain the original words and add reciprocal-time and integer-time
observations. The vacuum slot, original probability, recorded probability,
and the boundary term are all retained. Each finite comparison uses the
same coupling, mesh and volume for every earlier address. No arbitrary
shift of a word or independent choice of limit for a probe is allowed.

### Waiting times

[FinitePassage](RavelCloverNativeFinitePassage.lean) proves a bound on the
total spectral shortfall from a finite-horizon calculation. At step k an
entry incurs physical cost r(k) − r(k+1) until a passing comparison has
appeared. Passing once pays that entry at every later step. All earlier
tests are simultaneous on the original grid. A horizon may end with
unpaid entries, whose costs are included up to that horizon.

In `WholeSource`, `size` reads squared coordinate norms and `costAt`
computes this sum on the recorded law itself. By `same_prefix`, strict
comparisons pass back to the actual finite grids, with every prescribed
finite prefix of observations present. A single bound on `costAt` over
the finite horizons would give both nonvanishing and calibration. The
proof of that uniform bound is outstanding.

### Word tails

[WordBudget](RavelCloverNativeWordBudget.lean) assigns every contributing
placement to a nearby contributing placement on its own grid. A minimizer
exists by finiteness. The signed contributions are summed within the
resulting cells before norms are taken. The continuous test multiplier
is controlled by uniform continuity on its compact support. The proof
retains the order of the amplitude cutoff, multiplier, volume and mesh
quantifiers. The local cell estimate for pinned failures and the corresponding
fixed-volume signed estimate are outstanding.

### Temporal realization and extension

[HistoryIsometry](RavelCloverNativeHistoryIsometry.lean) proves that
the temporal trace space embeds isometrically in the complex L² space
of the recorded law. Equality of the mixed Gram entries gives the map
on finite linear combinations. The integer probes have zero orthogonal
complement, so continuity extends it to the entire trace space.
[Sampling](RavelCloverNativeSampling.lean) holds one positive time fixed
and lets the other approach zero. The sums accumulate inside the ordered
tube. Holomorphic uniqueness then extends sampled agreement along the
axis. The singleton continuation is handled separately.

The remaining construction must extend this sector to a spacetime
hierarchy with all field words and spectators. It must provide the
reconstruction axioms, uniform pure-phase operator-product estimates,
and the sampled and mixture identifications in `Coupled.Realization`.
The temporal embedding alone supplies none of the missing spatial fields.

## Earlier row construction

For any simple gauge group and any positive slope, `selection` chooses one
strict mesh sequence and a regular Wilson family. For every prescribed
strict volume sequence, it then chooses a strict subsequence. The kernel,
axial readings, spectral measure and word densities belong to this same
choice. The proof specializes `mobile_construction` with vacant auxiliary
history tracks and zero auxiliary tables because it uses only the conclusions
independent of these auxiliary probes. It retains the full insertion alphabet.

`ordered_alternatives` supplies either a hierarchy with all the required
properties or a row on which one of the following stages remains unfinished.

### 1. Convergence on separated tests

The two-point result constructs the smeared kernel. The all-order construction
also treats the words and tests listed in `Row.pairs` and `Row.mobile`.
A failure of the general step forces a pinned witness and a signed tail on
the translation quotient. `tail_exclusion` proves that `TailControl` rules out
such a witness. This requires a fixed-volume estimate and a second estimate
uniform over bounded continuous multipliers before the ordered limits.
The general tail estimates remain open.

### 2. Scale of the selected trace

A variation between two generic values of the kernel implies positive
spectral mass away from zero by `TwoPoint.variation`. Another route uses one
nonzero reading at fixed physical separation, via `anchor_iff`. Establishing
one such witness in the construction remains open.

On a nonzero spectrum, the unresolved alternative to positive calibration
contains long intervals of strict decline simultaneously on sufficiently
refined grids. `Row.calibration_of_prices` accepts any of three estimates
on the selected refinement. These are summability of the positive logarithmic
excess, convergence of the signed first-moment sums, or the local Wilson
comparisons in the eligible windows of `row_positive`. None of these
estimates has been proved for all the required rows.

Once the coefficient A is positive, the normalization is explicit.
For target B equal to three times the real dimension of the gauge Lie
algebra divided by π⁴, the multiplier is √(B/A). The result uses the native
axial reading and the same spectral measure.

### 3. Constructing the physical hierarchy

[Assembly.properties](RavelCloverNativeHierarchy.lean) integrates the
character correlations and transfers the resulting identity on separated
points to the full Wilson smear. For the selected character it evaluates
the two-point continuation at imaginary times −r/2 and r/2. The spectral
Gram identity yields the calibrated axial reading. The one-point boundary
limit gives centering from vanishing one-point continuation. The local
Wick theorem then supplies exclusion of finite mass-shell products.

[Assembly.expansion](RavelCloverNativePhaseExpansion.lean) proves the
operator-product estimate for the phase average from estimates uniform
over individual phases and spectators. The proof keeps the finite channel
sums inside the phase integral and absorbs multiplicative constants using
half the exponent slack.

The construction of a hierarchy satisfying `Reconstructed`, the identification
of its averaged and selected correlations in `Identifies`, and the
coefficient and pure-phase remainder estimates in `PhaseEstimates` are open.
In particular, the one-dimensional time boundary of the spectral measure
does not by itself supply the boundary distributions for all field words.

## Endpoint

`Row.discharge` and `complete_row` combine these steps.
`joint_of_estimates` requires a choice of slope and a single mesh per group
with suitable rows for each prescribed volume order. It returns the exact
public existence proposition. No external existence theorem is invoked.

The Wightman positivity implications in
[FieldContinuumPisotMassGap.lean](FieldContinuumPisotMassGap.lean)
consume a theory and decay information. They are downstream of reconstruction.

## Ordered refinement and first passages

[RavelCloverNativeOrderedExistence.lean](RavelCloverNativeOrderedExistence.lean)
gives a second route to the same endpoint. Its spectral input `PaidRows`
replaces the separate visibility and price requirements.

At index j put r(j) = 1/(j+1). The threshold is
(8 − 2/log(1/r(j)))/r(j). Its increase in one step is at most ten.
The mean energy tilted at r(j) is nondecreasing in j. Once the mean
clears a threshold, later cuts inherit that payment.

[RavelCloverNativeUVAncestry.lean](RavelCloverNativeUVAncestry.lean)
charges each increase only over its waiting interval. Interchanging the
two finite sums charges the initial deficit for at most the initial
radius and each new increment for at most ten times its physical wait.
This proves positivity when the waits are summable, even if their
lengths in lattice steps are unbounded.

[RavelCloverNativeUVInheritance.lean](RavelCloverNativeUVInheritance.lean)
constructs simultaneous placements whenever the physical readings on
the reciprocal radii are unbounded. The threshold and the two observation
radii are fixed before choosing a grid. For each finite prefix,
`Forest.common_row` gives arbitrarily fine common rows with distinct,
ordered odd addresses for each comparison. The first limit is the mesh
limit at fixed volume. The second follows the prescribed volume order.
`same_measure` cancels the common positive normalization within each
comparison. It never equates the Wilson laws of different grids.

Unbounded readings alone do not establish a summable waiting cost.
The open inputs to `joint_of_ordered_rows` are the signed higher-word
tail estimates, a simultaneously placed schedule with summable physical
waits, and the compatible reconstructed hierarchy and phase estimates.
