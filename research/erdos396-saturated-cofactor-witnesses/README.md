# Saturated cofactor witnesses for Erdős 396

This note concerns the registered step `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2`. The step asks for one integer $n$ at each width $k\ge5$, with prime-power saturation at $n+1$ for primes at most $k+1$, the ordinary carry test up to $2k$, and the cofactor carry test above $2k$. [Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/0ca080217254b5e748183607beb72068276c8e35/reductions/Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.lean)

## Exact witnesses

| Width $k$ | Witness $n$ | Progression modulus | Multiplier | Primes checked across rows |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 147949199 | 25200 | 5871 | 17 |
| 6 | 833298958799 | 1940400 | 429447 | 23 |

`Witnesses.lean` proves all three clauses for both witnesses. At width 5 the first row has a factor $37^2$ and its cofactor $108071$ carries at slots 1 and 2 in base 37. At width 6 the row $i=4$ has a factor $29^2$, and its cofactor $990842995$ carries at slots 1, 3, 4 and 6 in base 29. `Registered.lean` connects the certificates to the exact registered proposition, leaving widths $k\ge7$.

The search writes $A=n+1=M j$. Row $i$ has the form $(i+1)(A/(i+1)-1)$. The C++ search factors the rough residual $A/(i+1)-1$, then tests the carries of the full cofactor $(n-i)/p^e$. The Python replay independently verifies each primality claim by trial division, reconstructs every row and compares the carry count to Legendre's formula. The Lean witnesses use concrete prime certificates, divisibility checks and decidable carry counts.

## Small and intermediate primes

If $0<t<A$, $p^L\mid A$ and $\nu_p(t)<L$, then $\nu_p(A-t)=\nu_p(t)$. The prime power $p^{\nu_p(t)}$ divides both $A$ and $t$. Divisibility of $A-t$ by the next power would imply divisibility of $t$ by that power.

Consequently, sufficiently large powers at $n+1$ make $\nu_p(n-i)=\nu_p(i+1)$ at every small prime. Multiplying over all rows gives $\nu_p\binom{n}{k+1}=0$ at those primes. For $k+1<p\le2k$, imposing $p\mid n+1$ gives $p\nmid n-i$ for each row. `Saturation.lean` proves that $((2k)!)^2\mid n+1$ jointly suffices for these two clauses at any width $k\ge1$. The search uses the smaller exponents $\max(\nu_p((k+1)!),1+\lfloor\log_p(k+1)\rfloor)$ for $p\le k+1$ and exponent one at intermediate primes.

## Exact high-prime tests

For a row $r=n-i>0$, write $e=\nu_p(r)$ and $c=r/p^e$. The carry count of $c+c$ is at most $\lfloor\log_p(2c)\rfloor$. An accepted row therefore satisfies

$$
p^{2e}\le2r.
$$

For $p\mid r$ and $p^3>2r$, the tail condition is equivalent to $e=1$ and $p\le2((r/p)\bmod p)$. At this size the cofactor has at most one possible carry slot. Both statements are proved in `TailBounds.lean`.

## Dickson traces and the power of two

At every width $k\ge5$, the small-prime clause implies $16\mid n+1$ because $6!\mid (k+1)!$. For the first-kind Dickson trace $D_m(t)$ at parameter 1, `TraceObstruction.lean` verifies

$$
16\mid D_m(t)+4 \quad\Longleftrightarrow\quad t\equiv12\pmod{16}\ \land\ m\text{ odd}.
$$

In particular, both $D_m(3)+2$ and $D_m(3)+3$ fail the condition at 2 for every index.

For each $t\equiv12\pmod{16}$ and each $s\ge4$, exactly one index class $m\equiv1\pmod4$ modulo $2^{s-2}$ satisfies $D_m(t)+4\equiv0\pmod{2^s}$. There is also exactly one such class with $m\equiv3\pmod4$. With $V_m=(D_m(t), D_{m+1}(t))^{\mathsf T}$, the recurrence is $V_{m+1}=T V_m$, where

$$
T=\begin{pmatrix}0&1\\-1&t\end{pmatrix},
\quad
T^4=\begin{pmatrix}1-t^2&t^3-2t\\2t-t^3&1-3t^2+t^4\end{pmatrix}.
$$

Thus $T^4=I+8B$ with odd off-diagonal entries and even diagonal entries in $B$. Squaring yields $T^{4\cdot2^a}=I+2^{a+3}B_a$ with $B_{a+1}=B_a+2^{a+2}B_a^2$ and $B_0=B$. Each $B_a$ has the same entry parities as $B$. For odd $m$, the recurrence modulo 4 gives $D_m(t)\equiv0$ and $D_{m+1}(t)\equiv2$. The first coordinate therefore satisfies

$$
D_{m+4\cdot2^a}(t)-D_m(t)\equiv2^{a+4}\pmod{2^{a+5}}.
$$

Starting at $s=4$, this doubles the image at each level within either odd class modulo 4. The map $u\mapsto D_{4u+b}(t)$ gives a bijection from classes modulo $2^{s-4}$ to residues congruent to $t$ modulo 16, for $b=1,3$. In particular it reaches $-4$. The numerical replay checks this lifting through modulus $2^{15}$. The Lean module certifies the exact modulo 16 statement. The simultaneous odd-prime and tail requirements for these traces remain open.

## Replay

Use the catalogue's formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With the directory on the Lean path, compile `Saturation.lean` before `Witnesses.lean`, `TailBounds.lean` and `TraceObstruction.lean`. `Registered.lean` additionally imports the registered parent reduction.

```sh
python3 certify_witness.py exact-5.json exact-6.json
python3 replay_trace_lift.py
c++ -std=c++17 -O3 -Wall -Wextra -Werror find_witness.cpp -o /tmp/erdos396-find-witness
/tmp/erdos396-find-witness 5 5871 5871
/tmp/erdos396-find-witness 6 429447 429447
```
