# Transition spectrum of a singular return packet

Use the same realized trap, ordered return pair and native packet as
`JointSpectral.joint_packet` in [JointReturnReading.lean](JointReturnReading.lean).
Write $H$ for the neutral Hamiltonian and $X$ for the diagonal matrix
of signed separations of its unmatched overlap states.

## The existing coupling

The [native velocity](../Foundations/Substitutions/Model/PisotMassGap.lean)
has entries $V_{ab}=H_{ab}(X_{bb}-X_{aa})$. Hence $V=HX-XH$.
Use the real orthonormal eigenbasis $U$ of $H$ used by
[masses](../Foundations/Substitutions/YangMills/PisotMass.lean).
Put $X'=U^*XU$ and $V'=U^*VU$. Inserting $UU^*=I$ in both products gives

$$
V'_{ij}=(E_i-E_j)X'_{ij}.
$$

For a moving packet $c^2=\mathrm{speedSquared}>0$ and $E_i=c^2 m_i$.
Therefore a transition is active exactly when $m_i\ne m_j$ and
$X'_{ij}\ne0$. The machine's extra factor of $\mathrm i$ in the
Hermitian velocity leaves the squared modulus unchanged.

## Shared history

Use the squared matrix element as the transition strength and multiply
by the two sheets' joint return coefficient. The paired cut identity
`weight_exact` gives, for every sequence $h$ and depth $k$,

$$
S_{ij}(h,k)=g^2\big((m_i-m_j)c^2 X'_{ij}\big)^2,
\qquad g=\mathrm{gain}(R,\mathrm{false},\mathrm{false})\ne0.
$$

If all entries vanished, the selection rule would give $V'=0$ and
unitary conjugation would give $V=0$. Thus some fixed pair has positive
strength simultaneously for all $h,k$ in every moving singular packet.
In a degenerate eigenspace individual entries refer to the chosen basis.
The sum of their squared moduli over two complete eigenspaces is invariant
under orthogonal changes of basis within each.

## What this tests in the hierarchy

The candidate obtained by using each absolute **mass difference** as the
mass argument of the previous scalar kernel is

$$
F(r)=\sum_{i,j}S_{ij}\,\mathrm{radial}(|m_i-m_j|,r).
$$

This choice of kernel is an additional modeling assumption. For positive
$r$, zero differences have zero coefficient. Each remaining term equals
its one-mode track by `track_value`. Concatenation of the finite list of
tracks therefore reproduces $F$ exactly as a public `wickProfile`.
The centered trace exclusion rules out this identification even with
the exact transition weights. It does not rule out the transition
spectrum as an input to other observables.

## Full operator trace

The [native module](../Foundations/Substitutions/YangMills/TransitionSpectrum.lean)
defines `interactionTrace` in the original overlap basis. For
$G_a=U\operatorname{diag}(a)U^*$, its `trace_expansion` gives

$$
\operatorname{Tr}(V^* G_a V G_b)
=\sum_{j,i}|V'_{ij}|^2 a_i b_j.
$$

The [history interface](TransitionSpectrum.lean) multiplies this trace
by the joint return weight. I used the previous radial shell propagator
for each positive mass and the constant 1 for the stationary sector.
These choices give $a_i=b_i=G(m_i,r)$. The ordered continuation retains
these two masses in each term. Its scalar boundary values agree at
spacelike separation. This comparison is pointwise and does not prove
an operator identity on a common domain.

For every moving packet, the trace is positive for $r>0$.
The finite double sum gives an exact list of public tracks with zero,
one or two propagators per term. The theorem `fullTrace_excluded`
rules out identifying that sum with the centered trace near zero.
The separate test `mixedTrace_excluded` allows continuous, possibly
nondiagonal matrix propagators. Continuity at zero forces the scaled
short-distance limit to vanish. The proof makes no assertion about
singular matrix propagators in general or a limit of growing packets.
