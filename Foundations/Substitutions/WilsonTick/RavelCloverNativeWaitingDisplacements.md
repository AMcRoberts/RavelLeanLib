# First passage on the recorded Wilson law

Fix the selected record, a positive coupling slope and a starting index
$i$ with $r_i\le e^{-1}$. Write $r_n=1/(n+1)$, $t_n=r_n-r_{n+1}$,
$G_n=\|X_{2n+1}\|^2$ and $b_n=(8-2/\log(n+1))(n+1)$.
Here $X$ is the coordinate in the original joint history. A mark $j$ is
paid on edge $h\ge j$ exactly when
$$
 r_h<G_{i+h},\qquad e^{b_{i+j+1}t_{i+h}}G_{i+h}<G_{i+h+1}.
$$
The strict inequalities keep the matches on all sufficiently fine
original grids, in mesh-before-volume order, for any fixed finite list.

## Unpaid suffix

Write $F_k$ for the marks in $[0,k]$ that have received no payment
before cut $k$. Then $|F_k|=\operatorname{count}(k)$ directly.
This bookkeeping identity cannot force a future payment.

In the substitution proof, the free family is chosen across all windows
before selecting the tile to be inserted. Independence is pairwise and
tests common descendants at every later depth. Its cardinality is bounded
by the geometry. The translations used for the depth argument are relative
positions of overlapping tiles. The ages below measure elapsed steps.
Using bounded age as evidence for a uniform matching depth would therefore
be circular.

A payment of $j$ pays every earlier mark on the same edge since
$b_{n+1}-b_n\ge6$. Consequently $F_k=[a_k,k]$ with $a_0=0$.
The index $k$ itself is always free. A mark which remains free at $k$
was free at every intervening cut since its birth.

## Recentring the ages of unpaid entries

Translate the cut to the origin. With age as positive displacement the
complete configuration is $D_k=k-F_k=[0,k-a_k]$. The union $U$ of all
these intervals is downward closed. Its finite truncation through cut $N$
is exactly
$$
 U_N=[0,B_N],\qquad B_N=\max_{k\le N}(k-a_k).
$$
This is an equality of sets of integers. No binning of the energy coordinate
occurs. At cut $k+1$ let $v_k$ be zero if the first visibility inequality
fails and otherwise the logarithmic secant
$(\log G_{i+k+1}-\log G_{i+k})/t_{i+k}$. Log convexity of the common
Laplace integral orders the visible secants, and visibility persists.
Hence $a_{k+1}$ is the first $j\le k$ with $b_{i+j+1}\ge v_k$, or $k+1$
if there is none. In particular truncation does not affect a single
earlier configuration.

## Depth from displacements

If $U=[0,B]$, a mark born at $j$ must be paid by edge $j+B$.
Otherwise it would have displacement $B+1$ at cut $j+B+1$. This gives
a common depth $B+1$, including the birth edge. It is sharp since a
realized displacement $B$ witnesses survival through $B$ edges.
The same proof applies before $N$ with $B_N$ whenever $j+B_N+1\le N$.
The exact physical cost through any cut $K$ then obeys
$$
 \sum_{k<K}t_{i+k}|F_k|\le (B+1)(r_i-r_{i+K}).
$$

The displacement bound has an exact test in terms of the Wilson reads.
For any fixed nonnegative integer $B$,
$$
 U\subseteq[0,B]\iff
 \forall k\ge B,\quad v_k>b_{i+k-B+1}.
$$
Indeed at cut $k+1$ the absence of displacement $B+1$ is the payment
of $k-B$. Conversely that payment clears the entire older prefix.
This also pinpoints what must be uniform in a transport of the finite
displacement argument. Finiteness of each $U_N$ alone does not bound $B_N$.

## Maximal windows and exact payment without a fixed depth

There is a second use of maximality which eliminates all interference
between overlapping waits. Fix a horizon $K$. Starting at $a=0$ set
$D=i+a+1$. Take the largest integer
$$
 1\le d\le\min(D,K-a)\quad\text{such that } a\in F_{a+d-1}.
$$
It exists because $a\in F_a$. Advance to $a+d$ and repeat to $K$.
The windows are disjoint and exhaust the cut indices. Write
$z=d/D$, $P_a=(|F_a|/D)^2$ and $W_a=\sum_{h<d}t_{i+a+h}|F_{a+h}|$.

For every nonterminal window, $|F_{a+d}|\le 2d$. Indeed, when $d<D$,
maximality gives a payment of $a$ at edge $a+d-1$, clearing all older
marks. When $d=D$, the entire population is at most $a+d+1\le 2d$.
Thus the outgoing potential is at most $4z^2$.

Within the window $h+1\le |F_{a+h}|\le |F_a|+h$. The first inequality
uses the unpaid suffix and the second counts births. Since
$1/(4D^2)\le t_{i+a+h}\le 1/D^2$, summing yields
$$
 \frac{z^2}{8}\le W_a\le z\sqrt{P_a}+\frac{z^2}{2}
 \le \frac{P_a}{2}+z^2.
$$
Consequently, writing $Q_K$ for the sum of $z^2$ over these windows,
$$
 \boxed{Q_K/8\le\operatorname{costAt}(K)\le
 1/(2(i+1)^2)+3Q_K.}
$$
The terminal potential is never used. There is no cutoff loss.

## A finite displacement estimate with growing depth

Fix $C>0$. All windows with $d\le C\sqrt D$ together cost at most
$4C/\sqrt{i+1}$ in $Q_K$, uniformly in $K$. Indeed
$$
 z^2\le C d D^{-3/2}
 \le 4C\big(D^{-1/2}-(D+d)^{-1/2}\big),
$$
by rationalizing the difference and using $D+d\le2D$.
Sum over the disjoint windows. More generally $d\le CD^{1-\eta}$
for $0<\eta\le1$ gives the bound
$2^{1+\eta}C(i+1)^{-\eta}/\eta$ by integrating $x^{-1-\eta}$.

Thus any divergence must persist after removal of every such family
of windows. For each remaining window of length at least two, the
original law obeys $v_{a+d-2}\le b_{i+a+1}$. This is the simultaneous
failure of every matching edge for the oldest mark of that window.
The uniform bound on the contribution of these longer windows is open.

## Logarithmic lengths and the surviving family

Write $x=\log D$, $y=\log(D+d)$ and $z=d/D$. In the windows above,
$0\le z\le 1$ and $x\ge 1$. The logarithm inequalities
$z/2\le y-x\le z$ give $y\le 2x$. Therefore every window satisfying
$zx^2\le M$ has
$$
 z^2\le M z/x^2\le 4M(1/x-1/y).
$$
This covers windows up to $MD/\log^2 D$. Their disjointness gives a
total at most $4M/\log(i+1)$ independently of the horizon.

In [the Lean development](RavelCloverNativeWaitingBound.lean),
\(\texttt{actual_payment}\) uses the coarser one-window potential
estimate $W_a\le P_a+2z^2$. Set $x_k=\log(i+k+1)$ and write $A_K$
for the waiting cost. The construction returns a disjoint list $L$
of actual unpaid windows with $zx^2>M$. With
$B(L)=\sum_{w\in L}z_w^2$, the resulting two-sided statement is
$$
 B(L)/8\le A_K\le r_i^2+24M(1/x_0-1/x_K)+6B(L).
$$
The lower estimate (\(\texttt{disjoint_lower}\)) holds for every
disjoint list of unpaid windows inside the horizon. It follows by summing
the triangular population bound over genuinely disjoint ranges.
For the upper estimate each selected window has
$v_k\le b_{i+a+1}$ on all edges $a\le k<a+d-1$. Its last edge may pay.
The unconditional estimate $B(L)\le 2(x_K-x_0)$ follows by summing
$z^2\le z\le 2(y-x)$. This last estimate grows with $K$.
A uniform estimate for $B(L)$ over those remaining windows has yet
to be established.
