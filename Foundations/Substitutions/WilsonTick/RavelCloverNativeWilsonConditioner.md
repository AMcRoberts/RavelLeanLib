# Wilson conditioner

The general allocation criterion is in [WilsonCanonical](RavelCloverNativeWilsonCanonical.lean).
The direct first-entry estimate is in [WilsonLate](RavelCloverNativeWilsonLate.lean).
The construction transports a Pisot overlap calculation to the integer
Wilson grid whenever the native demand fits the terminal occurrence
masses. The general existence of these weights is open.

## Which index measures what?

* A Wilson tick is a single integer time address. The normalization of
  one mesh interval is the reciprocal of the denominator $D=N+2$.
* Cut $k$ observes the reciprocal radii $r_{i+k}$ and $r_{i+k+1}$, with
  $r_j=1/(j+1)$. The resulting band contains all integer addresses from
  the smaller address, inclusive, to the larger address, exclusive.
* At an occupied tick, rank $r$ reads mark $k-r$. Payment is exactly
  the existing Wilson predicate `Passage.Hit`, including its visibility
  test and comparison at the original odd addresses.
* A common clock maps rank to substitution depth. The clock is monotone
  and cofinal. There is no assumption on how many ticks a mark waits.

## Order of limits

Choose the starting cut, the Pisot substitution and its lengths, and the
clock once. For each finite horizon $K$, use the ordered filter
`CloverSplit.nested`, refining the mesh at fixed volume before passing to
the volume limit. A plan at that horizon covers every shorter prefix
on the same grid.

[WilsonResolution](RavelCloverNativeWilsonResolution.lean) explains why
this order matters. On a fixed grid, a long interval of reciprocal radii
has the same odd address, 3. At the transition to address 1, the grid
retains a stack with height growing linearly in $D$. The theorem
`finite_resolution` excludes plans with summable clock weights that must
also cover this unresolved region at arbitrarily fine meshes.
`prefix_resolves` proves that every fixed prefix eventually has distinct
successive addresses.

## The allocation problem

[WilsonGluing](RavelCloverNativeWilsonGluing.lean) uses the parent index
in the literal substituted word. It constructs every earlier allocation
from one terminal table and extends the table beyond the observed
depth by normalized child lengths.

[WilsonAllocation](RavelCloverNativeWilsonAllocation.lean) shows that
two sets of compatible terminal occurrences are nested or disjoint.
It allocates a smallest set first and proves necessity and sufficiency
of the resulting finite inequalities.

[WilsonRanks](RavelCloverNativeWilsonRanks.lean) groups occurrences by
first payment rank. An observation ending before its first payment may
use any later bin. Bin $K$ includes survival to the horizon.

For a fixed target, [WilsonCanonical](RavelCloverNativeWilsonCanonical.lean)
uses exactly one nonnegative weight $s_b$ for each realized return
overlap $b$. The number of these variables is independent of the grid
and horizon. Repeated child occurrences still contribute separately.
With $H_{br}$ the geometric mass from root $b$ in bin $r$, let
$c_r=\sum_b s_b H_{br}$. The equations in `NativeWeights` are

$$
\sum_{r=0}^{K} c_r=D,\qquad
\operatorname{exactDemand}(r)\le c_r,\qquad
\operatorname{tailDemand}(r)\le\sum_{j=r}^{K} c_j.
$$

The theorem `canonical_family` proves that the existence of such weights
in the order of limits above is equivalent to having a conditioner.
No spectral limit or summability is a field of that definition.

## First passage and the endpoint

[WilsonClock](RavelCloverNativeWilsonClock.lean) proves
`one_passage_iff`. Once a conditioner exists, a single passage of mark
zero at a fixed horizon on frequently occurring grids suffices for the
three series and calibration. If the waiting ages were unbounded,
one such passage forces the clock to advance at every sufficiently
large rank.

[WilsonPassage](RavelCloverNativeWilsonPassage.lean) obtains the passage
from recurrent peak bands or from a strict comparison at two positive
times. [WilsonNative](RavelCloverNativeWilsonNative.lean) proves the
exact alternative. If there is no first passage, for every fixed
$r\le K$ the native tail divided by $D$ converges to
$r_{i+r}-r_{i+K}$. Its limiting value as $K$ grows is $r_{i+r}$.

`canonical_transfer` needs the finite inequalities above and one rank
$r$ whose normalized supply after that rank stays below a common
$b<r_{i+r}$ on the same grids. It then yields the original waiting
series, unmatched mass series, logarithmic loss series, nonzero
spectrum and positive calibration. The recurrent-band route requires
the finite inequalities and recurrence instead of that extra strict
supply comparison. Neither route establishes those inputs for an
arbitrary Wilson row.

## Direct first-entry construction

[Renewal](RavelCloverNativeWilsonRenewal.lean) and
[Seed](RavelCloverNativeWilsonSeed.lean) implement the difference of
consecutive unmatched widths. For a realized noncoincident seed of
width $w$, place $D/w$ at this root and zero at all other roots.
Write $U_d$ for the unmatched width at clock depth $h(d)$ divided by
$\beta^{h(d)}$. The fraction newly matched in the next block is

$$
p_d=(U_d-U_{d+1})/w.
$$

The total first-entry supply through block $K$ is $(w-U_K)/w$.
The terminal histogram keeps the remaining width in the last bin.
[Entry](RavelCloverNativeWilsonEntry.lean) derives the first block
from Pisot decay so that $p_0$ covers the entire trace radius.

At cut $k$, take $a_k$ to be the least $d\le k$ with
$p_d<r_{i+k}$, using $k+1$ when the set is empty. The first cut
requiring a comparison exists because $\sum p_d\le1$ while the sum
of reciprocal radii diverges. That cut requests mark zero.

[RawEntry](RavelCloverNativeWilsonRawEntry.lean) retains only cuts where
$k-a_k$ is a new record among requested marks. A payment there is
inherited by every older mark. For each rank $d$, the remaining
unpaid bands lie below the address corresponding to $p_d$ in the
ordered limit. Subtracting the bottom address at the fixed horizon
absorbs rounding even when $p_d=r_{i+k}$. This gives a sufficient
allocation by the original finite inequalities.

[Late](RavelCloverNativeWilsonLate.lean) proves the unconditional estimate

$$
\sum_{k<K} (r_{i+k}-r_{i+k+1}) a_k \le \sum_{d<K}p_d \le 1.
$$

For each $d<a_k$, the whole tick weight is the drop of
$\min(p_d,r_{i+k})$ to $\min(p_d,r_{i+k+1})$. Sum by $d$ to telescope.
This proof needs no bound on the rate of advance of the clock.

For the original Wilson count, the sufficient comparison in
`Forest.late_transfer` uses $n=i+k-1$ and $j=k-a_k$ at each sufficiently
late record. With $R_n$ the raw clover reading at the odd address of
$r_n$ on one grid, it is

$$
R_{n+1}\ge \exp(\operatorname{threshold}(i+j+1)(r_n-r_{n+1})) R_n .
$$

Each fixed record requires this inequality eventually in the ordered
mesh and volume filter. A nonzero limiting spectrum gives eventual
visibility. From then on, `delayed_count` bounds the next native count
by $a_k+N+2$ for a finite initial delay $N$. This proves the three
series, first passage and calibration. The comparison and nonvanishing
remain to be derived from the Wilson dynamics. For a plan covering
even the initial observations, `raw_transfer` uses visibility at the
first requested edge and the comparison at every record.

## Real-time form of the Wilson comparison

[WilsonPhase](RavelCloverNativeWilsonPhase.lean) uses the joint
translations of [TimeAction](RavelCloverNativeTimeAction.lean). Let
$x$ be the trace state at $s/2$ placed at any spatial origin, and let
$U(v)$ translate it in real time. For the selected spectral measure
$\rho$, the theorem `placed_phase` gives

$$
\|x\|^2=\int e^{-sE}\,d\rho(E),\qquad
\operatorname{Im}\langle x,U(v)x\rangle
=\int \sin(vE)e^{-sE}\,d\rho(E).
$$

At every $s>0$, the supremum over $v>0$ of the second expression
divided by $v$ is the tilted first moment. The pointwise upper bound
uses $E\ge0$. The limit as $v$ decreases to zero follows by dominated
convergence with majorant $E e^{-sE}$. In particular, `phase_iff`
makes the following strict comparison exact, even for the zero measure.

$$
\exists v>0:\quad \operatorname{Im}\langle x,U(v)x\rangle
> vu\|x\|^2
\quad\Longleftrightarrow\quad
\int (E-u)e^{-sE}\,d\rho(E)>0.
$$

Use $s=r_{i+k-1}$ and $u=\operatorname{threshold}(i+k-a_k+1)$.
The theorem `records_cofinal` ensures arbitrarily late record marks.
Thus a strict comparison on every sufficiently late record excludes
the zero law. The tangent inequality then gives strict growth at the
next reciprocal radius. Ordered convergence places this on the original
grids, and the positive common scale cancels. The theorem
`real_time_transfer` applies the delayed series argument to these gains.
Proving the displayed sign on the required records remains open.

## Projection on disjoint Wilson intervals

[Dimension](RavelCloverNativeWilsonDimension.lean) writes the existing
Wilson weight as $w(r)=(r^3 r\log(1/r))^2$. The identity uses the
normalization of the trace legs. An identification of geometric
coordinates with physical translations would require a separate argument.

[Projection](RavelCloverNativeWilsonProjection.lean) uses the earlier
native disjoint selection. For an unpaid interval $(a,d)$ of length
$d\ge8$, use $j=i+a+1$ and $n=i+(a+d-2)$. The last observable edge
at the end of the interval starts at $n$. Write $x,y$ for the
normalized trace vectors at $r_j,r_n$. Once this edge is visible, its
failure forces

$$
2\log\frac{\operatorname{Re}\langle x,y\rangle}{\|y\|^2}
\;\ge\;\frac{3}{16}(d r_{i+a})^2.
$$

The two factors of four come from comparing the available rank
lengths $d-3,d-4$ with $d/2$ and the far radius with $r_{i+a}/2$.
The cap $d\le i+a+1$ comes from the native selector. The constant
is a sufficient estimate. No optimality is asserted.

Given a nonzero spectrum, the theorem `selected_family` puts the
initially invisible edges and short intervals in a single finite
budget $H$. For every horizon it selects an ordered disjoint list $L$
before either limit. Write $W(L)=\sum_{(a,d)\in L}(d r_{i+a})^2$.
The waiting cost is at most $H+6W(L)$.

[GridProduct](RavelCloverNativeWilsonGridProduct.lean) uses one raw
Wilson reading function $R$ on one grid throughout the list. Each
argument is evaluated at its original odd address. The product is

$$
P_L=\prod_{(a,d)\in L}
\frac{w(r_j)R((r_j+r_n)/2)^2}{w(r_n)R(r_n)^2}.
$$

The midpoint is formed before rounding. The common normalization
cancels, and the limit of the product is the exponential of the
sum of the projected logarithms above. For a nonzero spectrum,
unbounded waiting cost would force, for **every** $c<3/16$ and every
finite $B$, a list on which $P_L>\exp(B+cW(L))$ eventually on the
ordered grids. This is `GridProduct.forced_growth`.

Conversely, `GridProduct.growth_transfer` consumes a fixed positive
Wilson anchor and a uniform $B,c$ with $c<3/16$ for which the opposite
weak inequality holds frequently for each admissible disjoint list.
It yields the three series and calibration. Establishing the anchor and
that product estimate from the Wilson law remains open.

## Conditioning on the Wilson planes

[VacuumProduct](RavelCloverNativeWilsonVacuumProduct.lean) adds the
same envelope to both raw readings. After normalization the auxiliary
channel has weight one. The original clover observable and waiting
predicate are unchanged. If the original spectrum vanishes, the new
product retains the full geometric weight ratio. Theorem
`unconditional_selection` covers this case as well as the nonzero case.
Consequently `augmented_transfer` derives the fixed-scale anchor and
all three series from one product estimate.

[Midpoint](RavelCloverNativeWilsonMidpoint.lean) factors the weight as
$w(t)=t^6(-t\log t)^2$. Concavity of $-t\log t$ and the arithmetic
and geometric mean inequality give, at $z=(x+y)/2$,

$$
\frac{w(x)w(y)}{w(z)^2}
\le \exp\left[-6\left(\frac{x-y}{x+y}\right)^2\right].
$$

For a selected window $(a,d)$, take $j=i+a+1$, $n=i+(a+d-2)$,
$x=r_j$, $y=r_n$ and $b=d r_{i+a}$. The hypotheses $8\le d\le i+a+1$
give $6((x-y)/(x+y))^2\ge25b^2/96$. This lets the midpoint-to-fine
comparison spend any rate below $(3/16+25/96)/2=43/192$ on $b^2$.

[Hazard](RavelCloverNativeWilsonHazard.lean) uses
$Y_q=1+\operatorname{read}(2q+1)$ and $h_q=(Y_q-Y_{q+1})/Y_q$.
Reflection positivity gives $0\le h_{q+1}\le h_q<1$ on resolved
addresses. Each strip uses the integer interval
$[l,r)=[\operatorname{oddScale}(y),\operatorname{oddScale}(z))$.
Disjoint windows give disjoint intervals even before the mesh limit.

[Planes](RavelCloverNativeWilsonPlanes.lean) translates the clover source
to time slice 2. Each clover uses the adjacent plaquette rows, so the cut
at slice 4 places the source and every resolved target in opposite open
slabs. Their common exterior consists of tangential links on planes
0 and 4. With $F$ the conditional centered source and $G_q$ the
conditional centered target at slice $2q+3$, the exact reading is

$$
h_q=\int \frac{\mathrm{scale}^2}{Y_q}
        F(U)\bigl(G_q(U)-G_{q+1}(U)\bigr)\,d\mu_W(U).
$$

Both conditional reads integrate the original Gibbs weights. The
integral retains the original Wilson marginal. No independence of the
two planes is assumed.

[Curvature](RavelCloverNativeWilsonCurvature.lean) expresses the full
response $T=\sum_{q=l}^{r-1}h_q$ as

$$
T=(r-l)h_{r-1}
+\sum_{q=l}^{r-2}(q+1-l)
\frac{X_qX_{q+2}-X_{q+1}^2 + X_q-2X_{q+1}+X_{q+2}}
     {Y_qY_{q+1}},\qquad X_q=Y_q-1 .
$$

The reflection determinant and second difference are individually
nonnegative. [StripLimit](RavelCloverNativeWilsonStripLimit.lean)
sandwiches $T$ between $(1-h_l)\log(Y_l/Y_r)$ and
$\log(Y_l/Y_r)$. At fixed positive endpoints $h_l\to0$, so the
two-plane integral tends to
$\log(1+G(y))-\log(1+G(z))$ for the selected axial reading $G$.
A uniformly positive response on one fixed strip along a frequent
set of grids suffices for the anchor.

### The outstanding estimate

[StripTransfer](RavelCloverNativeWilsonStripTransfer.lean) gives a
sufficient single-window estimate. Let $A(k)$ be the Pisot first-entry
rank defined above. For some common $D\ge0$ and $c<43/192$, the
required comparison on each unpaid window of length at least eight is

$$
T\ge\log\frac{w(z)}{w(y)}
     -D(r_{i+a}-r_{i+a+1})A(a)-c b^2 .
$$

Each window may use its own frequent set of ordered grids. The proof
passes to the limit for each window separately before combining them.
Distinct starts charge the Pisot rank series only once.
`strip_transfer` then yields the anchor, the three series and calibration.
The displayed lower bound on the response is open. The unconditional
nonnegativity of the determinant and second difference does not by
itself give the required magnitude. The aggregate version in
`plane_transfer` also allows different strips to compensate one another.

## Direct Pisot contraction on the two-plane integral

[PisotPlanes](RavelCloverNativeWilsonPisotPlanes.lean) calls
`PisotSpec.OverlapCoincidence.unmatched_decay` from
[OverlapCoincidence](../Dynamics/OverlapCoincidence.lean). Pisot uses one
common depth with a matched descendant of every realized overlap. Finiteness
provides a smallest positive overlap width and a largest parent width.
Dividing the first by the inflated second gives a uniform positive fraction.

For an original seed of width $w$, let $u_d$ be its normalized unmatched
width at depth $dK$, divided by $w$. The same theorem gives
$u_d\le\theta^d$ with $\theta<1$. On the conditioned Wilson strip $[l,r)$
assign the rightmost fraction $u_d$ to the surviving cohort, splitting a
boundary cell exactly. The fractions are monotone in the address and
sum to $(r-l)u_d$. The integrated Wilson hazards are antitone. The
opposite-order form of Chebyshev's sum inequality therefore gives

$$
0\le R_d\le u_d T\le\theta^d T,
\qquad \sum_d R_d\le T/(1-\theta).
$$

Here $T$ is the full two-plane response and $R_d$ is the response
allocated to the unmatched suffix. This placement is an ordered allocation
of first-entry masses. It does not identify a Wilson payment event with
a particular symbolic coincidence. The bound is relative to $T$.

[FirstEntry](RavelCloverNativeWilsonFirstEntry.lean) uses the same split
for both signs. For geometric charge $G$, block $d$ contributes
$(u_d-u_{d+1})G-(R_d-R_{d+1})$. Stop at the first $d$ for which
$\theta^d |G|$ is smaller than the reciprocal-radius increment at
the window start. This is finite before choosing the grid. The cumulative
signed charge is exactly $(1-u_d)G-(T-R_d)$.

[Matched](RavelCloverNativeWilsonMatched.lean) sums these signed charges
over the selected disjoint family $L$, giving $M(L)$. Distinct starts
make the total omitted charge at most $r_i$. The unconditional theorem
`Block.horizon` gives a constant $H$ and for each horizon $K$ a list
with $\operatorname{costAt}(K)\le H+6W(L)$ and, for each $\epsilon>0$,
eventually on the ordered grids,

$$
(43/192)W(L)\le M(L)+r_i+\epsilon.
$$

The endpoint `GridProduct.pisot_transfer` constructs its block from the
original Pisot theorem. It requires the upper estimate
$M(L)\le D+cW(L)$ with $c<43/192$ frequently for each admissible list.
That estimate concerns the matched charge and remains open. The
geometric series for $R_d$ alone does not give it.

## What cancels at matched descendants

In [UnmatchedDecay](../Dynamics/UnmatchedDecay.lean), `slow_comp`
expands each inflated row and cancels the intersection by
`Finset.sum_sdiff`. Every shared tile has the same contribution on
both sides. The two weighted Wilson rows initially agree on cell
fractions only. [Cancellation](RavelCloverNativeWilsonCancellation.lean)
isolates the term they do share.

On one resolved strip write $T=R_0$ for the actual response, $G$ for
the geometric charge, and $C_d=u_d T-R_d$. The refined estimate
`Block.left_exact` gives $0\le C_d\le\theta^d T$. At first entry
the signed charge is exactly

$$
(u_d-u_{d+1})(G-T)+C_d-C_{d+1}.
$$

Each interior credit occurs once with each sign. Since $C_0=0$, the
sum through the first $k$ blocks is $(1-u_k)(G-T)-C_k$. Thus every
prefix is bounded above by $\max(0,G-T)$. The absolute convergence
and the full sum $G-T$ are proved by `Block.all_entries`. No choice
of first-entry depth cancels the total difference between the two
original masses.

[Crossings](RavelCloverNativeWilsonCrossings.lean) uses the exact strip
limit to express this difference as a fall in the height
$H(t)=\log w(t)+\log(1+S.\mathrm{timeRead}(t))$ from the midpoint to
the fine radius. Each falling window contributes the interval
$(H(y),H(z)]$, empty for a nonfall. `count_levels` splits the sum of
its lengths into union length and repeated coverage. A height crossed
$m>0$ times contributes once to the union and $m-1$ times to repeats.

`crossing_horizon` gives the unconditional finite-horizon conclusion.
For every horizon there is an ordered disjoint family $L$ with the
previous cost bound and

$$
(43/192)W(L) \le r_i + |\mathrm{visited}(L)| + \mathrm{repeats}(L).
$$

`crossing_alternative` shows that a divergent waiting series would
require arbitrarily small vacuum-adjusted normalized readings at
arbitrarily late unpaid endpoints, or repeated coverage exceeding
$D+cW(L)$ for every fixed $D$ and $c<43/192$ on some such family.
The alternatives need not be exclusive. `crossing_transfer` supplies
the anchor and all three series given a lower floor on these endpoint
heights and a corresponding repeat bound. Those inputs remain open.

## First entry on the energy line

[EnergyEntry](RavelCloverNativeWilsonEnergyEntry.lean) retains the energy
coordinate when comparing consecutive normalized readings. For a fixed
energy $E$ the contribution is $f_k(E)=w(r_k)e^{-r_k E}$. The sign of
$\log f_k(E)-\log f_{k+1}(E)$ is the sign of
$\operatorname{breakEven}(k)-E$. The two neighboring thresholds bracket
the break-even value, so every energy enters the losing side exactly
once. With $e$ the first such index at or after $i$, the theorem
`loss_sum` gives

$$
\sum_{k\ge i}\max(0,f_k(E)-f_{k+1}(E))=f_e(E).
$$

This is pointwise in energy. The argument for the whole measure avoids
assuming the peak on the right is integrable.

[EnergyCut](RavelCloverNativeWilsonEnergyCut.lean) splits the given
spectral measure at $R$, into low and high readings $L,H$. When
$0\le L\le B$, removing $L$ can reduce the measured height drop over
$0<s\le t$ by at most $A(t)-A(s)$, where
$A(t)=\log(1+B/(1+H(t)))$. Both readings increase as the radius
decreases. The correction telescopes on disjoint intervals and costs
at most $A(r_i)$ once for the entire list. The estimate
`low_read_price` supplies $B=e^{vR}G(v)$ for any $v>0$.

In `moving_horizon` first select the disjoint Wilson list using
`crossing_horizon`. For any $a\ge0$ let $R=\exp(1+aW)$ with
$W$ its sum of squared widths, and take $v=1/R$. The result is

$$
(43/192-8a)W \le r_i+\log 2+9+
  \sum_{w\in L}\operatorname{drop}(H,i,w).
$$

The right side still uses the auxiliary vacuum inside
$\log(w(t)(1+H(t)))$. In particular the last sum can be large even
when $H=0$. The theorem controls the cost of removing low energies.
It does not establish the complementary upper estimate.
`tail_transfer` needs that last sum at most $D+cW$ with
$c+8a<43/192$ to supply the anchor, the series and calibration.
