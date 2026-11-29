# Additional repeated primes in the 3-free branch of Erdős #1052

In Pixelstorm44's registered even-third-prime branch, put
$a=v_2(n)$, $j=v_{17}(a)$, and let $S$ be the set of odd prime divisors of
$n$ of exponent at least two. The hypotheses include $a=4\pmod 8$,
$17\in S$, $354689^2\mid n$, and $2879347902817\in S$. They also force
every prime divisor of $n$ congruent to 2 modulo 3 to have even exponent.

The original seed argument produces $j+1$ distinct repeated primes
congruent to 2 modulo 3 from $16^{17^j}+1$. The third prime is 1 modulo
3 and is disjoint from them. Here are additional disjoint repeated
primes forced by the anchored supplier congruences.

| Required residue at the source | Additional prime divisors in $S$ |
| --- | --- |
| $e_{17}=25708463418\pmod{51416926836}$ | $5,29,89,137,1361,11969,211889,2698649$ |
| $e_{354689}=239945658568\pmod{479891317136}$ | $353,1553,2129,5441,6689,7793,72353,1286561$ |
| $e_{2879347902817}=64\pmod{128}$ | $257,3329$ |

Each prime in a row divides the source term at the stated residue and
hence at every exponent in that congruence class. Each is 2 modulo 3,
so it is repeated. None divides $16^{17^t}+1$ at any depth $t$.
If it did, the order of 2 would be exactly $8\cdot17^r$ for some
$r\le t$. The integer replay computes the exact orders. The Lean
certificate uses the order's divisibility by both $p-1$ and
$8\cdot17^t$, with small modular exponent checks at 4, 68 or 136.

Lean proves $|S|\ge j+10$ if either anchored congruence holds and
$|S|\ge j+18$ when both hold. The third row gives the separate bound
$|S|\ge j+4$. These are lower bounds on the repeated support. The
registered step also needs a uniform upper bound on $a$.

## Reproduction

Run `python3 replay.py` for the 18 independent trial-division and
modular-order certificates. From the pinned Formal Conjectures
checkout with its Mathlib cache, run `lake env python3 /path/to/verify.py`.
The script verifies the public reduction pins, builds their imports and
the three local modules, and checks the axioms of the resulting proofs.
[Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/52347)
