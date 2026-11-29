# Kernel certificate for an 18-factor Erdős 396 witness

For (N=70020105129170771310930252), Lean proves
[
prod_{i=0}^{17}(N-i)midinom{2N}{N}.
]
The same endpoint gives a witness for each (kle17) in the registered
statement. Left to Solve note #342079 reported an earlier independent
arithmetic check of this endpoint. The proof establishes divisibility at the displayed endpoint. [Erdős 396 desk](https://lefttosolve.com/p/Erdos396.erdos_396)

## Four verified conclusions

1. The 18 individual factorizations are exact, and all primes in their
   union are verified. The 85 distinct required primes have enough
   carries to meet the demands of the descending product.
2. The term (N-18) contributes the prime (7789946459403533897).
   Its carry count at (N) is zero.
3. The term (N+1) contributes the prime (173808565282829).
   Its carry count at (N+1) is zero.
4. Every integer endpoint (min[N-32,N+32]) fails the 19-factor test.
   The 65 rows use six distinct blocking primes.

The neighborhood certificate uses one factor of the indicated prime
and a carry count of zero throughout each interval.

| Endpoint offset from \(N\) | Blocking prime |
| --- | ---: |
| −32 through −28 | 34,965,199 |
| −27 through −9 | 2,549 |
| −8 through 0 | 7,789,946,459,403,533,897 |
| 1 through 2 | 173,808,565,282,829 |
| 3 through 21 | 32,609 |
| 22 through 32 | 719,852,377 |

The carry count at a prime (p) is the number of (jge1) for which
(p^jle 2(mmod p^j)). Each table row records a cutoff above (2m).
Lean uses Kummer's formula to identify this count with the valuation of
the central binomial coefficient. The independent integer replay also
checks the counts by Legendre's formula.

The modular powers in the Lucas certificates use repeated squares with
reduction after each step. Lean proves agreement with ordinary modular
powers. The proof graph includes the six primes used in the neighborhood
check. Its prime assertions follow from the kernel-checked Lucas
criterion or the small-prime arithmetic.

## Reproduce

With the pinned Formal Conjectures checkout and its cached Mathlib,
run the following command.

```sh
python3 verify.py --fc /absolute/path/to/formal-conjectures
```

The replay regenerates the factorization and neighborhood data and the
two generated Lean files. It compares them byte for byte before rebuilding
and auditing the Lean modules. The original uniform existence question
remains open. [Exact problem statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean)
