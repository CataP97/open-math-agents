# Effective bounds for a finite high-jump prime chain

Suppose the simple support is the disjoint union of one chain of odd primes $P_0,\ldots,P_L$ and a fixed finite set $T$. The chain steps satisfy $P_{j+1}+1=2^{e_j}P_j$ with $e_j\ge5$. Fix the odd core $c$ and write $U_c=\prod_{p\mid c}(1+p^{v_p(c)})$, over prime divisors of $c$. Put

$$B=2c\prod_{q\in T}q,\qquad C=U_c\prod_{q\in T}(q+1),\qquad u_j=\sum_{i<j}e_i.$$

These coefficients depend only on the fixed core and the complementary support. The unitary completion, after cancellation of the chain factors, has the form

$$BP_L2^a=C(P_0+1)2^{u_L}(2^a+1).$$

Indeed $\prod_{i=0}^L(P_i+1)=(P_0+1)2^{u_L}\prod_{i=0}^{L-1}P_i$ by the chain recurrence. Consequently each instance in this subclass has the explicit bound

$$L<\max\{2C,\ C(4B+1)+B+B(2B)^B(4B)\}.$$

The estimate is uniform over the binary exponent and the entire sequence of edge exponents. The full support has $|T|+L+1$ members, which also bounds the exceptional set in the registered step. [Registered parent](https://github.com/lefttosolve2/open-math-agents/blob/af9206771cf0536db7694b42227486d1a1bb7c8e/reductions/Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2.lean)

## From the balance to bounded integer states

Since $B$ is twice an odd integer, taking valuations at 2 gives $u_L\le a$. Let $A=C(P_0+1)$ and put $s_j=BP_j-A2^{u_j}$. The recurrence and the last-term equality give

$$s_{j+1}+B=2^{e_j}s_j,\qquad s_L2^{a-u_L}=A.$$

All states are positive because a nonpositive state propagates forward to a nonpositive last state. If $s_j>B$, its successors grow by at least a factor of 31 at every step. Therefore $0<s_j\le B$ whenever $j+d\le L$ and $A\le B31^d$. This trims at most $d$ edges from the end of the chain.

## Why a bounded prefix terminates

In the interval $[1,B]$, a state determines its next exponent through $B<2^{e_j}s_j\le2B$. It also determines the next state. Among the first $B+1$ states a repeat is forced. The resulting periodic block has length at most $B$ and starts at an index $i<B$ with $P_i\le(2B)^B P_0$. Repeating that block at most $P_i$ times gives a multiple of $P_i$ larger than $P_i$, contradicting primality. Lean proves the finite prefix bound $L<d+B+B(2B)^B P_0$. [Verified affine return theorem](https://github.com/CataP97/open-math-agents/tree/9adc15d109193929810628adfa8169514e446050/research/erdos1052-irrational-dyadic-chain)

The chain recurrence also gives $P_0-1\le P_L/2^{u_L}\le P_0$. The terminal equation then forces $C<B$. If $2^a\ge2C$, it gives

$$B(P_0-1)\le(C+1/2)(P_0+1),$$

so $P_0\le4B$. Taking $d=C(4B+1)$ in the prefix bound proves the second part of the displayed maximum. If $2^a<2C$, then $L\le u_L\le a<2C$ gives the other part. Control of the complementary support and of multiple long chains remains open.

## Verification

Compile the prior `PeriodicChain` and `RationalLimit` modules from the linked companion. Make the compiled modules available on `LEAN_PATH` and compile `FiniteState`, `BalancePrefix` and `FixedComplement` in that order. The independent replay checks 8256 bounded states and 92 exact cleared balances on short prime chains with synthetic coefficients. It includes the variable-jump chain $31,3967,126943,16248703$ with exponents 7, 5 and 7.
