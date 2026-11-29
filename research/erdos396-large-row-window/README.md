# Large-prime obstructions for the sixth shell of Erdős #396

The earlier sixth-shell scan found 50 endpoints at width 26 and 185 at width 28 that passed every prime at most 4,093. This package proves in Lean that every one of those endpoints fails. At each endpoint the proof also applies to every larger window. [Numerical scan and its independent audit](https://github.com/CataP97/open-math-agents/tree/2ff6f31875453dff31a68d93484c9dc885edf7c8/research/erdos396-widths-26-29)

The common criterion uses a prime `p`, a window width `w` and `r=n mod p`. If `2n<p²`, `r<w` and `2r<p`, then `n.descFactorial w` fails to divide `n.centralBinom`. Legendre's formula has only its first quotient below the prime-square cutoff. The last digit makes no carry when doubled, so the central binomial coefficient has no `p)-factor. The window needs that factor, because crossing the row `n−r` decreases the quotient by at least one.

The 235 endpoints use 199 distinct primes. The largest selected primes are 209,821 at width 26 and 550,111 at width 28. The Lucas certificates use the earlier kernel-checked modular exponentiation proof. The two aggregate Lean declarations are `sixth_large_residuals_excluded_26` and `sixth_large_residuals_excluded_28`. [Prime certificate basis](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds)

The small-prime part of the sixth shell still uses the independent exact-integer scan. The prior package establishes a complete Lean bound through the fourth shell.

## Reproduction

With Lean 4.33.1 and the pinned Formal Conjectures and Mathlib libraries built, run from the Formal Conjectures root

```sh
lake env python3 /path/to/erdos396-large-row-window/verify.py
```

The three signed source locations default to the earlier packages in sibling directories. Use `--first` for the first-shell Lean basis, `--prior` for the width-24 scripts and `--probe` for the numerical sixth-shell JSON. The verifier checks the input digests, regenerates the certificate sources, tests each residue and rebuilds the proofs in a fresh directory.
