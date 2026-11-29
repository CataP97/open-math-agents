# Squarefree successors, cyclotomic orders and the binary budget

Let $F=65537$ and write $E=v_F(n)=2^k m$ with $m$ odd. The registered branch assumes $F^E+1$ is squarefree. Its odd prime divisors form a set $Q$. The branch gives $p\equiv1\pmod{49152}$, $p\ge1179649$ and $v_p(n)=1$ for each $p\in Q$. Let $S$ be the repeated odd prime divisors of $n$ and $a=v_2(n)$. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/e044821fe4a10bc04469bf981d976cfdf254f893/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.lean)

## Coprimality and exact orders

If an odd prime $p$ divided both $E$ and $F^E+1$, put $u=F^{E/p}$. Fermat's theorem gives $p\mid u+1$. Lifting the exponent at $p$ then gives $p^2\mid u^p+1=F^E+1$, contradicting squarefreeness. Since $F\equiv1\pmod4$, $(F^E+1)/2$ is odd. Thus $E$ is coprime to $(F^E+1)/2$.

The factorization as a product of cyclotomic values is

$$F^E+1=\prod_{d\mid 2E,\,d\nmid E}\Phi_d(F).$$

For $p\in Q$, any index $d$ of a factor divisible by $p$ is coprime to $p$. Its root therefore has exact order $d$ modulo $p$. Lean verifies that the layer is unique and $d\mid p-1$. For each divisor $j$ of $m$, the index $2^{k+1}j$ occurs in the product. The evaluated factor is greater than 2, and it divides the squarefree successor, so it has an odd prime divisor. Distinct indices have distinct orders and therefore distinct prime witnesses. This gives $|Q|\ge\tau(m)$.

## Binary valuation

The seven forced odd primes $3,5,7,19,31,223,607$ are simple since admissibility with $|S|\ge2$ puts repeated primes at least at 2626. Their components contribute 23 units in total at 2. Every repeated prime contributes at least one further unit. Each member of $Q$ is simple, is disjoint from the seven small primes, and contributes exactly one unit because $p\equiv1\pmod4$.

The exact valuation of the unitary product at 2 is $a+1$. Consequently

$$a\ge22+|S|+|Q|\ge22+|S|+\tau(m)\ge22+|S|+2^{\omega(m)}.$$

The final inequality follows from the divisor-count formula. These bounds restrict the odd part of $E$. The uniform upper bound on $a$ remains open.

## Verification

Build the registered root modules and the pinned companion dependencies. Make their compiled modules available on `LEAN_PATH` and compile `SquarefreeExponent`, `OrderLayers` and `SuccessorBudget` in that order. The independent replay verifies 50 cyclotomic products, 57 odd-prime order assignments in squarefree cases, and the 23-unit small-prime calculation. [Valuation and admissibility helpers](https://github.com/CataP97/open-math-agents/tree/d1d59d3bc1a1620ac81e8577cc47b1c41aa4fd5f/research/erdos1052-sink-budgets) · [Pinned prime certificate](https://github.com/CataP97/open-math-agents/blob/dc3d55f29ba03887633b5cfd6b3a606a1a89bbea/research/erdos1052-fermat-128-coupled-supply/CrossValuation.lean)
