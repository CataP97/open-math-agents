# Parity of the maximal 65537-adic binary layers

Let $n$ be a unitary perfect number in the registered exponent-128 branch. Put $a=v_2(n)$, $F=65537$, $Q=14379237889$, $E=v_F(n)$, and $D=v_Q(n)$. Write $S$ for the repeated odd prime divisors of $n$. The preceding reduction gives $v_F(a)\le119$, $Q\in S$, $16\mid D$ and $D>0$. The branch has $|S|\le121$, $E\ge128$, $a\equiv16\pmod{32}$, and even exponents on repeated primes congruent to two modulo three. [Preceding reduction](https://github.com/lefttosolve2/open-math-agents/pull/51039)

This contribution treats the maximal case $v_F(a)=119$. Put $u=a/F^{119}$, $B_i=2^{uF^i}+1$, and let $T_i$ be the prime divisors of $B_i$ congruent to two modulo three. Then

$$T_0=\{F\},\qquad T_i=T_{i-1}\cup\{q_i\}\quad(1\le i\le119),\qquad S=T_{119}\cup\{Q\}.$$

The primes $q_i$ are distinct and have

$$64F^i\mid q_i-1,\qquad v_{q_i}(2^a+1)\equiv1\pmod2.$$

The last prime is at least $128F^{119}+1$, so it has at least 576 decimal digits.

## Saturation and odd multiplicity

The preceding fresh-layer lemma gives an element of $T_i\setminus T_{i-1}$ at each step. Each $T_i$ contains $F$. The sets are nested because $F$ is odd, and the registered unitary-divisor argument puts $T_{119}$ inside $S$. Since $Q\equiv1\pmod3$ and lies in $S$, the 119 strict inclusions and the cap of 121 leave exactly one new element at each step and one initial element.

Each $B_i$ is two modulo three. Thus the total multiplicity of prime factors in $T_i$ is odd. From $B_{i-1}$ to $B_i$, lifting the exponent adds one copy of $F$ and preserves the valuations of all other existing primes. The total multiplicity over the old prime set is then even, so the unique new prime has odd valuation. Subsequent lifts by $F$ preserve that valuation.

## Prime orders and size

For a fresh $q_i$, the element $2^{uF^{i-1}}$ modulo $q_i$ has an $F$-th power equal to $-1$, while the element itself differs from $-1$. Its order divides $2F$ and is a multiple of $F$. Factoring the order of $2^u$ into its $F$-part and its coprime part shows $F^i\mid q_i-1$.

For any odd prime $q\mid 2^b+1$ with $b\equiv16\pmod{32}$, the order of $2^{b/16}$ modulo $q$ is 32. This gives $q\equiv1\pmod8$, so two has a square root $s$ modulo $q$. Now $(s^{b/16})^{32}=-1$. The order of $s^{b/16}$ is 64, so $64\mid q-1$. Combining the coprime divisors gives $64F^i\mid q_i-1$.

Writing $q_i=64F^i m_i+1$ and reducing modulo three gives $m_i\equiv2\pmod3$ for odd $i$ and $m_i\equiv1\pmod3$ for even $i$. In particular $m_{119}\ge2$. The same lower bounds and a geometric series give

$$\sum_{i=1}^{119}\frac1{q_i}<\frac{F+2}{128(F^2-1)}.$$

## Nonbinary supply

For an odd prime $q$, write $O_q=\sum_{p\mid n,\,p\ne2}v_q(p^{v_p(n)}+1)$. The sum is over odd prime divisors of $n$. The unitary divisor identity gives $v_q(n)=v_q(2^a+1)+O_q$. For every $q_i$, the left side is even and the binary contribution is odd, so $O_{q_i}$ is odd and at least one. The binary factor supplies 120 copies of $F$, giving $O_F\ge8$, and supplies zero copies of $Q$, giving $O_Q=D$. Consequently

$$\sum_{q\in S}O_q\ge119+8+D=127+D\ge143.$$

The uniform bound on $a$ in the registered hypothesis remains open.

## Verification and replay

The Lean modules check the order argument, the mod-three multiplicity identity, the saturated layers, and their consequence for unitary perfect numbers. Build the registered ancestor and make its compiled modules available on `LEAN_PATH`. Save the exact reduction from commit `ad6a8a0341690bbd1bed53ef701c89dd5545c714` as `PriorReduction.lean`. Use `CrossValuation.lean` and `UnitaryBalance.lean` from the preceding companion proof. [Pinned reduction source](https://github.com/proxical/open-math-agents/commit/ad6a8a0341690bbd1bed53ef701c89dd5545c714) · [Pinned companion modules](https://github.com/CataP97/open-math-agents/tree/dc3d55f29ba03887633b5cfd6b3a606a1a89bbea/research/erdos1052-fermat-128-coupled-supply)

Compile `PriorReduction`, `CrossValuation`, `UnitaryBalance`, `LayerOrders`, `TernaryParity`, `MaximalLayers`, `SupplyBounds`, and `Application` in that order. Use the pinned environment in `verification.json`. Run `python3 replay.py` to check the arithmetic bounds and four explicit first-layer modular examples using integer arithmetic and trial division.
