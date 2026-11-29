# Two generations of prime support in the squarefree window

Partial result for [Erdős #1052](https://www.erdosproblems.com/1052) and the high-depth remainder of [PR #95578](https://github.com/lefttosolve2/open-math-agents/pull/95578). Let `n` be unitary perfect, write `E=v_65537(n)` and `k=v₂(E)≥10`, and use the branch’s squarefree divisor `D∣65537^(2^k)+1`. Every prime dividing `D` is simple in `n` and is 1 modulo `2^(k+1)`. Let

```text
Q = ∏_{p|D} (p+1)/2
C = 3·5·7·19·31·3967 = 245339115.
```

Lean proves that `C D Q ∣ n` and `gcd(C D,Q)=1`. The 65537 component supplies `D`, since `E/2^k` is odd. The nine mandatory simple primes supply `C`. These components are disjoint from the simple primes of `D`, which supply `Q`. Every prime of `CD` has exponent one in `n`, so none of these primes can occur in `Q`. If `s` is the number of prime factors of `D`, the product bound also gives `C D² ≤ 2^s n`. [Earlier successor residue](https://github.com/CataP97/open-math-agents/tree/01d3aa7d001deb22ef70ee565ae5067b70f4f45e/research/erdos1052-squarefree-window-residue)

The nine mandatory factors have product of abundance ratios `2147483648/1073818813`. For any disjoint selection of additional prime powers `p^e` in `n`, Lean bounds the sum of their reciprocals by `76989/1073741824`. In particular, each such prime power is at least 13947, and at most one additional simple prime can be below 25000. The branch puts every repeated odd prime at least at 25000. Thus an odd prime of `Q` below 13947 must be one of 223, 607 or 7933. This gives the general bound `p ≥ 27893` for the window primes.

The factor certificates sharpen the bound at the following depths.

| Depth `k` | Lower bound for every prime of `D` |
| ---: | ---: |
| 10 | 79,873 |
| 11–13 | 638,977 |
| 14–16 | 2,752,513 |
| 17 | 16,515,073 |
| 18 | 28,311,553 |

Each candidate below its cutoff has a proper divisor or a half-successor with a forbidden small prime. Lean checks all 567 records and connects the cutoffs to the branch’s repeated support hypotheses. The argument further restricts the factors in the window. The uniform upper bound on `v₂(n)` remains open.

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With the imports built, run the verifier from the Formal Conjectures root.

```sh
lake env python3 /path/to/erdos1052-window-successor-support/verify.py \
  --root-reduction /path/to/Erdos1052.erdos_1052.R1.lean \
  --window /path/to/erdos1052-squarefree-window-residue \
  --mass /path/to/erdos1052-nonfermat-abundance
```

The verifier rebuilds the exact root reduction, ten pinned dependencies and seven new modules. It regenerates the checked factor lists. An independent sieve checks all candidates and replays the disjoint product and low layer identities. [Root reduction](https://github.com/lefttosolve2/open-math-agents/blob/c884c6a09164f6cbd6b71f8f5ae5597986b35322/reductions/Erdos1052.erdos_1052.R1.lean) [Abundance dependency](https://github.com/CataP97/open-math-agents/tree/1c605394ccabc35b48a44a15967bf6a9e6afd615/research/erdos1052-nonfermat-abundance)
