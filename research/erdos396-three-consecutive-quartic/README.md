# Three consecutive quartic rows with a uniform large-prime cutoff

For $u\equiv3\pmod6$, define

$$N(u)=\frac{(u^2-4)(u^2-3)}6.$$

The three downward rows have these factorizations.

| Offset | $6(N-i)$ | Factor that can contain a prime above $2u$ |
| --- | --- | --- |
| 0 | $(u^2-3)(u^2-4)$ | $u^2-3$ |
| 1 | $(u^2-6)(u^2-1)$ | $u^2-6$ |
| 2 | $(u^2-7)u^2$ | $u^2-7$ |

The other factors split through $u-2,u+2$, $u-1,u+1$, or $u$. The Lean result is

$$v_p\bigl(N(N-1)(N-2)\bigr)\le v_p\binom{2N}{N}\qquad(p>2u).$$

At $u=15$, the complete divisibility holds for $N=8177$. This is a witness in the family for the three-term case. The registered problem asks for a witness for every window length. [Registered statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean#L37)

## The second-digit calculation

Suppose $p>2u$ divides the row at offset $i$, and write

$$u^2-d=p\ell,\qquad N-i=pm,$$

where $d$ is $3,6,7$ at the respective offsets. Then $0<4\ell<p$. Since $u^2\equiv3\pmod6$ and $p^2\equiv1\pmod6$, the values of $\ell^2\bmod6$ are $0,3,4$. Multiplying out the row and cancelling $p$ gives the exact second-digit residues

| Offset | Expression for $6m$ | Value of $6(m\bmod p)$ |
| --- | --- | --- |
| 0 | $p\ell^2-\ell$ | $6p-\ell$ |
| 1 | $p\ell^2+5\ell$ | $3p+5\ell$ |
| 2 | $p\ell^2+7\ell$ | $4p+7\ell$ |

Each displayed residue lies in $[3p,6p)$. Hence $p\le2(m\bmod p)$ and the second cut in doubling $N=pm+i$ is a carry. For a prime in this range, the active factor is smaller than $p^2$, the other factor is coprime to $p$, and the other rows differ by less than $p$. Consequently that single carry covers the full demand of the window. [Mathlib's Kummer formula](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean#L114)

## Compatibility with any fixed cutoff

Write $u=6t+3$. For $w=t(t+1)$ one has $N=6(36w^2+11w)+5$. The condition $t\equiv2\pmod{600000}$ fixes $N\equiv8177$ modulo $2^7$, $3^2$, and $5^6$. In the last case the extra factor of $5$ comes from $w-6=(t-2)(t+3)$. These respective depths preserve the sample's demands and enough carry cuts at $2,3,5$.

For each additional prime $7\le p\le B$, require $p\mid t$. Then $u\equiv3\pmod{6p}$, so $N\equiv N(3)=5\pmod p$. The three-term product is congruent to $60$ and has no demand at that prime. The Chinese remainder theorem combines these conditions and gives arbitrarily large $u$. The same parameters still have the uniform large-prime guarantee, leaving the moving range $B<p\le2u$ for further work. At $u=21$, the prime $31$ divides $N-2=31899$ while doubling $N=31901$ produces no base-$31$ carry.

## Verification

Compile `KummerTools`, `ConsecutiveRows`, `SeedWindow`, and `FixedCutoff` in that order with Lean 4.33.1 and the pinned project Mathlib. Run `python3 replay.py` for the direct exact binomial computation, 2500 large-prime cases over 1200 parameters, and 70 fixed-prime comparisons on six CRT parameters.
