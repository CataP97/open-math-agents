# Carry transfer across a prime-power anchor

In Erdős Problem 396, a window ending at `n) has terms
`n, n−1, …, n−w`. The question asks whether the product of such a window
divides `binom(2n,n)` for some endpoint at every width.

Fix a prime `p`. Choose an anchor `x=n−i` and put `j=w−i`. If
`p^e` divides `x` and `w<p^e`, every other term's valuation equals the
valuation of its distance from `x`. The full demand is

```text
v_p(x) + v_p(i!) + v_p(j!)
```

All existing Kummer carries at `x` occur above the first `e` places.
These carries survive adding `i). The low places contribute the carries
of `i+i` in addition. Thus the available valuation is at least

```text
v_p(binom(2x,x)) + v_p(binom(2i,i)).
```

For example, at `p=2`, `x=12`, `i=1`, and `j=2`, the window
`10,11,12,13` requires three factors of two. The anchor contributes two
carries, and the shift contributes the third.

For a prescribed prime, choose a positive integer `k` and impose

```text
x ≡ p^(e+k) − p^e mod p^(e+k).
```

Then `v_p(x)=e` and at least `k` high places carry. The entire prime
demand is paid as soon as
`e + v_p(i!) + v_p(j!) ≤ k + v_p(binom(2i,i))`. Lean verifies
this local criterion, a certificate for the product using one anchor per
prime, and the first CRT class for every nonnegative parameter.

## Finite search

For 19 terms, use `w=18`. At each of `2,3,5,7`, take the smallest
`e` with `p^e>18` and keep every offset that minimizes the required
number of high places in the class above. The eight combinations
have common period `7742895390720000`.

The first 2,048 endpoints in each class pay these four primes. An explicit
prime obstruction excludes every one of the 16,384 endpoints. The
independent replay verifies 13,626 distinct obstruction primes using
36,338 Lucas certificates and direct trial division for small primes.
It computes the demand from the actual 19-term product and the available
valuation from Legendre's formula. The finite exclusions leave the existence of a 19-term example and
the general existence question unresolved.

## Reproduce

With the Formal Conjectures, Mathlib, and Lean pins in
`verification.json`, run the full verifier.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```

Run `python3 check_crt.py` to check the finite exclusions without Lean.
The certificate is stored as compressed JSON. To rerun the factor search,
use `python3 crt_search.py 2048 output.json`.

This extends the earlier interval certificates and relates to the
small-prime CRT work in project note #349498.
[Earlier checked interval work](https://github.com/CataP97/open-math-agents/tree/289011bcb2271c7b808a5948dbb82c1763255335/research/erdos396-interval-obstructions)
