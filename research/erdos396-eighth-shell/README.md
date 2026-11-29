# Eighth binary-shell arithmetic at widths 26 through 29

Two exhaustive exact-integer enumerations together with a factorization
replay give the following computational lower bounds for a solution of
$n.\mathrm{descFactorial}(w)\mid n.\mathrm{centralBinom}$.

| Window width | Ruled out below | Masks | Binary deficits | Odd-prime deficits through 4,093 | Remaining large-prime witnesses |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 26 or 27 | $2^{31}$ | 11,460,949 | 5,708,472 | 5,747,675 | 4,802 |
| 28 or 29 | $2^{33}$ | 19,548,046 | 10,029,475 | 9,510,499 | 8,072 |

The binary demand restricts the enumeration to at most eight cleared
bits. The programs generate these masks by separate methods and
compare the full residual lists. Their odd-prime valuations use
equivalent remainder and factorial-quotient formulas respectively.

For each of the 12,874 residual endpoints $n$, factoring the window
gives a prime $p$ with $p^2>2n$, $n\bmod p<w$, and $2(n\bmod p)<p$.
Thus the numerator window has positive $p$-valuation and the central
binomial coefficient has zero $p$-valuation. The largest selected
primes are 2,683,697 and 4,677,509 for widths 26 and 28.
The adjacent widths contain these smaller windows.

The bounds in this package are computational. The verifier rebuilds
both enumerators, checks agreement including the complete residual
sets, and regenerates the large-prime list digests.

~~~sh
python3 /path/to/erdos396-eighth-shell/verify.py
~~~
