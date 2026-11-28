# Moderate-prime valuation failures for Erdős 396

For integers $w\le n<N$, put $D=n(n-1)\cdots(n-w+1)$ and
$C=\binom{2n}{n}$. For fixed $d\ge2$ and $T\ge\max(2,w)$, the number
of endpoints with a prime $p>T$, $p^d\le N$, $v_p(D)=1$, and
$v_p(C)=0$ is at most $208wN/d^2$.

## Counting the single-copy failures

A prime $p>w$ can divide only the term at offset $n\bmod p$. A base-$p$
digit at least $\lceil p/2\rceil$ guarantees a carry when $n$ is added
to itself. If $p^{2r+1}\le N$, then the prospective failures occupy at
most $w\lceil p/2\rceil^{2r}$ residue classes modulo $p^{2r+1}$.
Since $2\lceil p/2\rceil^2\le p^2$ for $p\ge3$, their number
$F_p$ satisfies $p\,2^r F_p\le2Nw$.

For a dyadic interval $2^j<p\le2^{j+1}$, every prime in the interval
divides $\binom{2^{j+1}}{2^j}$. Their product, bounded by that binomial
coefficient, gives at most $2^{j+1}/j$ primes for $j\ge1$.

Write $b=\lfloor\log_2 N\rfloor$ and
$r=\lfloor(\lfloor b/(j+1)\rfloor-1)/2\rfloor$. In every relevant band,
$p^{2r+1}\le N$. The elementary inequality
$(2r+3)^2\le13\cdot2^r$ gives
$b^2\le13\cdot2^r(j+1)^2$. The weighted sum $b^2\sum F_p$ within this
band is therefore at most $208Nwj$. The cutoff $p^d\le N$ allows only
$j\le b/d$. Summing over those bands gives the uniform estimate.

## Exact step

Choose $T=6dw+w+2$. The fixed-prime density lemma controls all primes up
to $T$. The square cover from @physbuzz controls the larger primes with
$v_p(D)\ge2$. For $d\ge\max(2,1248w)$, each of these classes and the
single-copy failures have at most $N/(6d)$ endpoints for sufficiently
large $N$. Thus the full failure count is at most $N/(2d)$.

At $w=18$, Lean checks the literal first hypothesis from merged
reduction #41708. It uses the established square cover and credits the source in
the file. The positive-density assertion for the remaining primes is open.
[Reduction #41708](https://github.com/lefttosolve2/open-math-agents/pull/41708)

Run `lake env lean` on `ModeratePrimeTails.lean` from the pinned
formal-conjectures checkout at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The exact theorem is
`CutoffExactText.solution`. Lean 4.33.1 reported only `propext`,
`Classical.choice`, and `Quot.sound`.

## Comparing the radical test with full witnesses

Let `F(N)` count the complete eighteen-term witnesses below $N$ and let
`G_d(N)` count endpoints below $N$ supplying one copy of each prime factor
whose $d$th power exceeds $N$. For every integer $r\ge1$, for all
sufficiently large $d$, and for all sufficiently large $N$ at that
$d,r$, Lean proves
\[
0\le G_d(N)-F(N)\le \frac{r+1}{2dr}N.
\]

A full witness passes the radical test. For an endpoint in the excess set,
choose a prime with a valuation deficit. Below the cutoff the first
hypothesis bounds the number of such endpoints by $N/(2d)$. Above the
cutoff, the radical test already supplies one copy, so a deficit requires
a square. Once $(36dr)^d\le N$, this prime exceeds $36dr\ge18$.
It divides at most one of the eighteen terms, so its square divides
that term. The square cover from merged reduction #41708 bounds these
endpoints by $18\lfloor N/(36dr)\rfloor$.

Consequently the second hypothesis of #41708 holds exactly when the
full witnesses have positive upper density. Indeed, if $G_d(N)>N/d$
for arbitrarily large $N$, using $r=2$ leaves $F(N)>N/(4d)$. Conversely,
if $F(N)>N/C$ for arbitrarily large $N$, then the radical test has
the required density at every $d\ge C$. The needed positive lower bound
remains open.

The declarations `moving_cutoff_approximation`,
`moving_cutoff_equivalence` and `eventual_cutoffs_of_H2`
are in [Erdos396CompatibilityDensity.lean](Erdos396CompatibilityDensity.lean).
They import the merged R3 reduction and the checked proof of the
moderate-prime bound. Run the following from the pinned checkout, with
the project's merged reduction library prepared and `proof_dir` set
to this directory.

```sh
lake build OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/ModeratePrimeTails.olean" "$1/ModeratePrimeTails.lean"' sh "$proof_dir"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/Erdos396CompatibilityDensity.lean"' sh "$proof_dir"
```
