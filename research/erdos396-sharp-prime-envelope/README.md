# Sharp single-prime window bounds for Erdős 396

Let $C_n=\binom{2n}{n}$, let $D_k(n)=n(n-1)\cdots(n-k+1)$, and let
$p$ be prime. This package determines the least endpoint $n\ge k$
with $v_p(D_k(n))\le v_p(C_n)$ for each $p$ and $k$.
[Erdős Problem 396](https://www.erdosproblems.com/396)

## Exact endpoints

For $p=2$, the first endpoint is
$\max\{k,2^{v_2(k!)}-1\}$. This includes widths zero through three.
The binary recurrence also gives $2^{v_2(C_n)}\le n+1$.

For odd $p$, write $m=v_p(k!)$ and $k_j$ for digit $j$ of $k$ in base
$p$, starting at $j=0$. The first endpoint is

- $k$ for $k<p$;
- $\max\{k,p+(p+1)/2\}$ for $p\le k<2p$;
- $\sum_{j=0}^{m-1}p^j\max\{k_j,b_j\}$ for $k\ge2p$, where
  $b_0=(p+1)/2$ and $b_j=(p-1)/2$ for $j>0$.

In the third range $k<p^m$ follows from $m\ge\lfloor k/p\rfloor$.
Within the first $m$ digits, payment at factorial demand $m$
requires every prefix to carry when $n$ is doubled and every prefix
of $k$ to be at most the corresponding prefix of $n$. The second
condition says that subtracting $k$ incurs no borrow. The combined
conditions are equivalent to $n_j\ge\max(k_j,b_j)$ in every digit.
This proves the asserted minimum by choosing every digit as small as
allowed.

## Prime-power bound

For all primes $p$ and $n<p^r$, the central coefficient has valuation
at most $r$. At $n=p^r-1$ it has valuation exactly $r$ and the
window has valuation $v_p(k!)$ for each $k<p^r$. Therefore a
$k$-window at prime $p$ is feasible below $p^r$ exactly when
$k<p^r$ and $v_p(k!)\le r$.

The first positive endpoint with at least $r$ central carries is
$(p^r+1)/2$ for odd $p$. For $p=2$ the first nonnegative endpoint
is $2^r-1$. These supply thresholds do not impose a window demand.

The results hold one prime at a time. Erdős 396 asks for a common
endpoint satisfying every prime. The simultaneous existence question
remains open. The supplied Kummer lemmas come from
the earlier checked package.
[Signed carry package](https://github.com/CataP97/open-math-agents/tree/c135fd8bc71aac68d5e9a0a74d384cdbb994b552/research/erdos396-signed-polynomial-carries)

## Reproduce

Use the Lean, Formal Conjectures and Mathlib pins in
`verification.json`. This command rebuilds all modules in an isolated
directory and repeats the independent factorial-floor-sum checks. The
replay checks 648 candidates for eight primes, verifies 376 minima by
exhaustive search, and tests 1,197 prime-power feasibility cases.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```
