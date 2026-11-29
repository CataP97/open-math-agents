# Shortest carry blocks for a prescribed prime valuation

Fix an odd prime $p$ and a row $m$ with $v_p(m)=e>0$. The first $e$ positions have zero remainder, so a prefix supplying $e$ carries must reach at least position $2e$. This observation uses the base-$p$ carry expression in the registered aligned-window step. [Registered hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/3c3b1d5adc6431e3b0c68f387478ad41b08be7d8/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.lean)

Write $m=p^ec$, and put $h=(p-1)/2$. There are exactly $h(h+1)^{e-1}$ residue classes of $c$ modulo $p^e$ which supply all $e$ carries in positions $e+1,\ldots,2e$. The first quotient digit is at least $h+1$. Once a carry enters a later digit, that digit can be as low as $h$. Thus the first digit has $h$ choices and the remaining digits each have $h+1$ choices.

## The smallest possible row

The smallest positive row with valuation $e$ and at least $e$ carries is

$$m=p^e\cdot\frac{p^e+1}{2}.$$

Any successful row must satisfy $p^{2e}\le2m$. For the displayed row, each quotient remainder at level $r\le e$ has double exactly $p^r+1$. Its first digit is nonzero, so the valuation is exactly $e$.

For $p=23$ and $e=3$, the quotient has digits 12, 11, 11 in increasing order of place. The row has carries in positions 4, 5 and 6. The endpoint one above it has only one upper-half digit, at position 3. This gives a local example where the actual carry count exceeds the sufficient digit count in the cyclotomic reduction. [Cyclotomic reduction](https://github.com/lefttosolve2/open-math-agents/pull/52168)

## Finite aligned sets

For any finite set of primes greater than the width $L$, one can prescribe their offsets and positive valuations independently. At a prime $p$ and offset $d$, require the endpoint to equal $d+p^e c$ modulo $p^{2e}$ with $c$ one of the accepted quotient residues. The prime-power moduli are pairwise coprime and coprime to $(L!)^2$. CRT provides arbitrarily large endpoints divisible by $(L!)^2$ with all the prescribed valuations and carry supplies. The Lean theorem allows an arbitrary finite set. The arithmetic replay gives an explicit width-19 endpoint at primes 23, 29 and 31 with valuations 3, 2 and 2.

The registered hypothesis asks for the carry comparisons at every prime that divides a row. The argument covers prescribed finite sets and leaves the varying tail primes open.


## Compatibility with the cyclotomic family

The same finite choice can be made inside a monomial endpoint family $X(t)=At^E$ for primes at which the parameter is unramified. Fix a starting parameter $t_0$ and a finite set of primes with $p\nmid AEt_0$ and $X(t_0)\equiv d_p\pmod p$. The verified one-digit lift from the preceding work changes the next digit of $X$ by a unit multiple of the next digit of $t$. At each level up to $2e_p$, compare the target residue with the current value to choose the desired digit, then apply that lift. CRT on the parameter residues modulo $p^{2e_p}$ combines the choices and permits arbitrarily large parameters. This is a written consequence of the one-digit lift. It applies to the chosen primes at which the starting congruence holds. [Verified monomial lift](https://github.com/CataP97/open-math-agents/blob/8a4b35809103f4d23d6dd59cafc784d899312df8/research/erdos396-cofinal-prime-power-margin/MonomialLifting.lean)

## Verification

Compile `CarryBlockCount`, `LocalSharpness` and `Alignment` in order in the pinned formal-conjectures environment, with this directory on `LEAN_PATH`. `python3 replay.py` checks the count on 129,981 quotient residues, checks 55,082 smaller exact-valuation rows and verifies the width-19 example.
