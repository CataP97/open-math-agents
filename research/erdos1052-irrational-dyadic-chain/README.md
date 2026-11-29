# Unary dyadic chains in the Erdős 1052 stripped forest

The registered step asks for one height bound on all singleton-child chains in the stripped balance, uniformly in the binary exponent $a$. The fixed odd denominator $d$ has one prime factor, so write $d=r^e$. A vertex $p$ is charged when $r\mid p+1$. The balance pays for at most $e$ charged vertices. [Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/5703304f6067f50bbe158dc3629b05879a113233/reductions/Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H1.R3.lean)

## Exact edge and resonance conditions

When the only ordinary child of an uncharged vertex $p$ is $q$, the numerator $p+1$ has precisely the prime factors $2$ and $q$. Closure excludes every other ordinary factor and the child's total valuation is one on the right side of the balance, so
$$
p+1=2^u q,\qquad u\ge1.
$$
Thus a unary chain of $N$ edges contains a pure dyadic stretch of length at least $\lceil (N-e)/(e+1)\rceil$ when $N>e$. The charged vertices can interrupt at most $e+1$ stretches. The balance, the charge budget and the exact singleton-child shape are proved in Lean.

The forbidden resonance in the registered step is
$$
2^k\prod_{q\in A}q=r^e\prod_{q\in A}(q+1),
\qquad A\subseteq\{r\}.
$$
The empty case is excluded by parity. In the singleton case the $r$-valuation is 1 on the left and $e$ on the right. Hence resonance holds exactly when $e=1$ and $r+1=2^k$. The nonresonance condition is automatic when $e\ge2$.

## Repeated blocks force a composite

In increasing order write a pure chain as $P_{j+1}+1=2^{u_j}P_j$ with $u_j\ge1$. A block of $K$ edge exponents acts on residues modulo the odd starting prime $P_0$ by a composition of invertible affine maps $x\mapsto 2^u x-1$. The orbit of zero returns to zero within $P_0$ block applications. If the same block occurs that many times, a later term among the first $K P_0$ edges is a multiple of $P_0$ and exceeds it. Lean proves this finite return bound and rules out every eventually periodic exponent sequence in an infinite pure prime chain.

## Irrationality of the limiting contribution

Put $U_j=\sum_{i<j}u_i$. The sequence $P_j/2^{U_j}$ decreases and $(P_j-1)/2^{U_j}$ increases. If $L$ is the limit of the first sequence, it follows that
$$
0<P_j-2^{U_j}L\le1.
$$
If $L=A/B$ were rational with $B>0$, set $t_j=B P_j-A2^{U_j}$. The integers $t_j$ would all lie in $[1,B]$, with $t_{j+1}+B=2^{u_j} t_j$. For a fixed $t_j$, exactly one exponent satisfies $B<2^{u_j}t_j\le2B$. The state therefore determines both the next exponent and the next state. A repeated state makes the exponent sequence eventually periodic, contradicting the affine obstruction. Lean proves existence and irrationality of the normalized limit.

The abundance factors of the vertices above $P_0$ telescope to $P_0/(P_j/2^{U_j})$. An infinite pure chain therefore has an irrational limiting abundance. This excludes a limiting configuration in which a single such chain accounts for an irrational factor and the other contributions tend to fixed nonzero rational factors while the total tends to the rational $2d/2^k$. Multiple growing components remain open.

There is also a finite consequence of the same integer-state argument. If a finite chain fits the inequality $0<P_j-2^{U_j}A/B\le1$ at every vertex, then $2^{u_j}\le2B$ and a state repeats among the first $B+1$ vertices provided those vertices exist. The repetition begins at an index $i<B$ with $P_i\le(2B)^B P_0$ and has period at most $B$. The affine return then excludes a chain with at least $B+B(2B)^B P_0$ edges. This bound is conditional on the rational interval, and a uniform bound for the registered step remains open.

## A bounded-complement case

Fix $d,k$ and a bound $K$ on the number of ordinary vertices outside a single pure dyadic chain. In this case the balance forces an upper bound on $a$.

Suppose instead that there are balances with $a\to\infty$. Along a subsequence the number of outside vertices is fixed and each of their ordered primes is either constant or tends to infinity. Their limiting abundance is a finite rational product. If the chain lengths are bounded, the same argument applies to the whole support. For unbounded lengths take a subsequence with lengths tending to infinity, and examine the ordered chain from its smallest prime. Either some prime at a fixed depth tends to infinity, or a diagonal subsequence stabilizes every fixed depth and produces an infinite pure prime chain.

For a chain starting at $P_0$, $P_j\ge2^j(P_0-1)+1$. Thus the tail reciprocal sum after depth $J$ is at most $2^{1-J}/(P_0-1)$. This also bounds the relative excess of the tail product by the exponential of that sum minus one. When a prime at a fixed depth tends to infinity, apply the same estimate starting at that depth to see that its entire upward tail tends to abundance one. When every depth stabilizes, the uniform tail estimate gives convergence to the limiting irrational abundance of the infinite chain.

The balance requires the total limit to be $2d/2^k$. In the infinite-chain case, multiplication by the positive rational outside contribution preserves irrationality. In the finite-limit cases, the limit is a product over a finite set of distinct allowed odd primes. For a nonempty set, its largest prime divides the denominator product, and it divides none of the factors $q+1$ in the numerator. Indeed $q+1$ is even and at most one larger than the largest prime. The empty product is one, whereas $2d/2^k>1$. Lean certifies the finite-product obstruction; the subsequence argument is given here. The unrestricted step can have multiple growing chains or unbounded numbers of smaller components.

## Replay

Use the pinned formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean path. Compile `PeriodicChain.lean` before `RationalLimit.lean` and `BalanceBudget.lean` before `RegisteredChain.lean`. The last module also imports the exact registered parent.

```sh
python3 replay.py
```

The arithmetic replay checks 2,880 modular blocks over odd primes up to 97 and every bounded integer-tail state for denominators up to 128. It reconstructs the full integer at each modular return and checks divisibility by the starting prime. The finite replay complements the quantified Lean theorems.
