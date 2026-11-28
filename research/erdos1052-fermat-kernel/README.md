# Fermat factors in the thick-kernel branch of Erdős #1052

Write $a=v_2(n)$ and $S=\{p\text{ odd prime}:p^2\mid n\}$. The Lean
results apply to the 223/991/1783 case of H3, with its small-prime list
and admissibility product. The uniform upper bound on $a$ remains open.
[Erdős #1052](https://www.erdosproblems.com/1052)

The product identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ forces the factors
of $F_k=2^{2^k}+1$ into $n$ if $a\equiv2^k\pmod{2^{k+1}}$.
Admissibility gives $4p\ge2101\lvert S\rvert+6299$ for each $p\in S$.
The listed odd primes below 1899 occur at most once. Consequently 5,
19, and 223 already supply the copies of 3, 5, and 7, respectively.
A prime excluded by the small-prime list also cannot divide a component
$1+p^{v_p(n)}$.

In each row, the obstruction primes divide $1+p^{2^j}$ in the listed
order, beginning at $j=0$. A corresponding odd multiple of $2^j$ in
$v_p(n)$ would reproduce that forbidden divisor. This forces the
exponent from a multiple of $2^j$ to a multiple of $2^{j+1}$.

| $k$ | Factor $p$ | Divisor of $v_p(n)$ | Obstruction primes |
|---|---:|---:|---|
| 7 | 59649589127497217 | 16 | 3, 5, 97, 113 |
| 7 | 5704689200685129054721 | 8 | 7, 277, 17 |
| 8 | 1238926361552897 | 8 | 3, 5, 17 |
| 9 | 2424833 | 4 | 3, 5 |
| 9 | 7455602825647884208337395736200454918783366342657 | 64 | 3, 5, 41, 17, 257, 193 |
| 9 | 99-digit factor of $F_9$ | 4 | 3, 5 |
| 10 | 45592577 | 64 | 3, 5, 41, 17, 97, 577 |
| 10 | 6487031809 | 2 | 5 |
| 11 | 319489 | 8 | 5, 37, 17 |
| 11 | 974849 | 8 | 3, 13, 281 |
| 12 | 114689 | 2 | 3 |
| 12 | 26017793 | 4 | 3, 5 |
| 12 | 63766529 | 4 | 3, 13 |
| 12 | 190274191361 | 2 | 3 |
| 12 | 1256132134125569 | 2 | 3 |

Pocklington certificates verify all listed primes. Lean computes every
divisibility and residue used in the table.
[Brent’s factorizations](https://maths-people.anu.edu.au/brent/pd/rpb161.pdf) ·
[Fermat factor list](https://www.fermatsearch.org/factors/faclist.php)

## Verification

Pinned formal-conjectures revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.

With the merged `OMAReductions` on `LEAN_PATH`, compile the local modules
`Erdos1052Pocklington` and `FermatPrimes` before checking
`FermatKernel.lean`. The final declarations include axiom audits.
