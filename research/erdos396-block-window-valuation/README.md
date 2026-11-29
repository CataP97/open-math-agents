# Exact block valuation tests for Erdős #396

Write $C(n)=\binom{2n}{n}$, $V_p(n)=\nu_p(C(n))$, and
$n=p^e u+r$ with $0\le r<p^e$. For a block of length $P=p^e$,
put $S=V_p(u)$ and $T=\nu_p(2u+1)$. The exact supply is
$S+V_p(r)+\mathbf 1_{2r\ge P}T$.
The block formula and first full-power case are due to
@ashish1909. `PeerBlocks.lean` reproduces notes 383399,
383403 and 383974 and exposes the two factorial lemmas for reuse.
[Project discussion](https://lefttosolve.com/p/Erdos396.erdos_396)

## First offset for a demand

For an odd prime $p$ and $e\ge1$, the least offset in the block
paying a prescribed valuation $d$ is

| Demand | First payable offset |
| --- | --- |
| $d\le S$ | $0$ |
| $S<d\le S+e$ | $(p^{d-S}+1)/2$ |
| $S+e<d\le S+e+T$ | $(p^e+1)/2$ |
| $S+e+T<d$ | No offset in the block |

The lower remainder at $(p^j+1)/2$ contributes exactly $j$.
Every smaller remainder contributes less. At the block midpoint
all $e$ lower carries and the full spill are available.
For example, with $p=3$, $e=1$ and $u=4$, the upper supply
is zero and the spill is two. The first offset paying three
units is $r=2$. A first payable offset need not predict
payment at all later remainders. For $p=3$ and $d=2$,
remainders 5 and 6 have valuations two and one.

At $p=2$, the spill is zero and the first offset is
$2^{\max(0,d-S)}-1$ when $d\le S+e$. Larger demands have
no paying offset. The proof follows the recurrence obtained
by peeling off the last binary digit.

## Complete window check

For a width $w\le n$ write $n-w=Pv+s$ with $0\le s<P$.
The balanced demand identity is

$$
\nu_p(n^{\underline w})+\nu_p(s!)=
 (u-v)\nu_p(P!)+\nu_p(u^{\underline{u-v}})+\nu_p(r!).
$$

Here $(p-1)\nu_p(P!)=P-1$. Comparing the right-hand side
with the supply plus $\nu_p(s!)$ tests the full $p$-part
of the window. The Lean theorem `full_window_test` proves
that the inequalities for all primes are equivalent to the
original falling-factorial divisibility, with a separate
choice of the block exponent for each prime.

If $p$ is odd, $w\le p$, $e\ge1$, $u>0$ and $r<w$,
the row $p^eu$ is the unique multiple of $p$ in the window
and its full demand is $d=e+\nu_p(u)$. The exact payment
criterion is $d\le S$, or $d\le S+1$ and $r\ge (p+1)/2$.

The universal existence of a paying window remains open.

## Reproduction

Run `python3 replay.py` for independent exact binomial and
falling-factorial arithmetic, including windows crossing
multiple blocks. From the pinned Formal Conjectures checkout,
run `lake env python3 /path/to/verify.py` to rebuild the Lean
modules and audit the declarations.
