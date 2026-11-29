# Valuation budget for a simple chain returning to a shared seed prime

Let $a=v_2(n)$ and suppose an odd prime $p$ divides $2^a+1$ exactly once in a unitary perfect number $n$. Write $d=v_p(n)$. Consider a returning chain with values

$$x_0=p^d,quad x_1=q_1,quad\ldots,quad x_t=q_t,quad x_{t+1}=p^f,$$

where the $q_i$ are simple odd prime components of $n$, $f\ge1$, and every edge is pure:

$$x_i+1=2^{e_i}x_{i+1},\qquad e_i\ge1.$$

The returned valuation satisfies $2f\le d$. Equality forces the local pattern $3^2\to5\to3$, with both binary edge exponents equal to one. In particular the exponent-two case at a shared seed prime is fully classified for this chain configuration. The same statement holds if the odd chain may have other incoming edges. [Registered parent](https://github.com/lefttosolve2/open-math-agents/blob/929542b294c069ce8080ed3a247516ad29945607/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.lean)

## Affine return

Let $D=2^{\sum_i e_i}$. Composition gives $p^d+S=Dp^f$, where $S$ is the sum of the binary place values for the proper prefix sums of the $e_i$. All these place values are distinct and smaller than $D$, so $0<S<D$. With $H=D-p^{d-f}$, one has $H\ge1$, $S=p^fH$, and

$$(p^f-1)H < p^{d-f}.$$

It follows that $f\le d-f$. Equality forces $H=1$ and $D=p^f+1$. There are at least two edges, so $4\mid D$. An even $f$ would give $p^f+1\equiv2\pmod4$, hence $f$ is odd and $p+1$ divides $D$. A prime of the form $p=2^v-1$ dividing $2^a+1$ must be $3$. Indeed, the Mersenne exponent $v$ is prime, and for odd $v$ the congruences $2^a\equiv-1$ and $2^v\equiv1\pmod p$ contradict each other. Now $3^f+1\equiv4\pmod8$ forces $D=4$, $f=1$, and the stated two-edge pattern.

## Other suppliers

Write $B$ for the sum of the $p$-valuations of all odd factors $r^{v_r(n)}+1$ other than the terminal supplier $q_t+1$. The unitary product identity gives $d=1+f+B$. If $B=0$, the full valuation is supplied by the binary seed and the return edge, so the equality case above is forced. For $p\ne3$, one has $B>0$ and $d\le2B+1$.

With a prime first successor and $p\ne3$ there is a stronger bound. Write $d=2^km$ with $m$ odd. In the quotient

$$\frac{(p^{2^k})^m+1}{p^{2^k}+1},$$

the numerator and denominator have the same binary valuation, so the quotient is odd. If $m>1$, it equals the sole odd prime factor $q_1$. This forces $p^{2^k}+1$ to be a power of two. For $k=0$ the binary seed then forces $p=3$. For $k>0$ the number is $2$ modulo $4$ and larger than $2$. Thus $m=1$, $d=2^k$ with $k\ge2$, and the first edge has $e_0=1$. In this case the other odd suppliers account for at least half of $d$, since $d\le2B$.

Wall's number gives an actual example with $d=4$, $f=1$, and $B=2$. Its chain is $5^4\to313\to157\to79\to5$, and the extra copies of $5$ come from $19+1$ and $109+1$. The example $90$ realizes equality with $p=3$. The registered uniform bound for arbitrary shared seed primes, where the returning chain may be absent or the edges may branch, remains open. [Wall's original paper](https://doi.org/10.4153/CMB-1975-021-9)

## Verification

Compile `ReturnPower.lean`, `UPNLedger.lean`, and `ReturnDegree.lean` in order in the pinned project environment, after building `OMAReductions.R_Erdos1052_erdos_1052_R2` at the pinned project revision. Run `python3 replay.py` to check 122729 affine candidate balances, including 30 positive remainders and both full unitary balances.
