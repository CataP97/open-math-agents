# Excluding nearby nineteen-factor windows in Erdős #396

Let (N=70020105129170771310930252), the previously certified endpoint with 18 descending factors dividing the central binomial coefficient. Each endpoint (n) in ([N-65536,N+65536]) fails the 19-factor condition. The full interval is verified by exact integer arithmetic with recursive Lucas primality certificates. Lean checks all 2,049 endpoints in ([N-1024,N+1024]) and the general obstruction for any interval width. [Earlier endpoint certificate](https://github.com/CataP97/open-math-agents/tree/a70ec0cfd729b12e8c4825861d6e0ee161b9fdc7/research/erdos396-eighteen-factor-certificate)

If a prime (p) divides (x), the factor (x) occurs in (n(n-1)cdots(n-18)) whenever (xle nle x+18). Suppose (2(x+18)<p^c) and
[
2(xmod p^i+18)<p^iqquad(1le i<c).
]
For each endpoint in that range, adding (n-x) then stays below the carry boundary at every level. Kummer's formula gives (v_pinom{2n}{n}=0), so the descending product cannot divide it.

The full cover uses 7,602 intervals and 7,501 distinct blocker primes. The integer verifier checks 32,225 recursive Lucas certificates together with 46 small primes, every common residue margin, and every endpoint independently by Legendre's formula. The Lean cover uses 118 intervals and 804 Lucas certificates. The existence of a nineteen-factor witness remains open.

## Prime powers

Lean also verifies a simpler test for short intervals. If (p^e\mid x) and (w<p), the carry count is nondecreasing on ([x,x+w]). For every level (i\ge1), the initial remainder is a multiple of (p), so adding at most (w) cannot wrap around (p^i). It suffices to check that the carry count at (x+w) is below (e). The Lean interval cover uses this test with (e=1). The independent arithmetic also tests 154 samples whose right endpoint has positive carry count and still has a deficit.

## Replay

Run `python3 verify.py --fc /path/to/formal-conjectures` with the pinned checkout, Mathlib cache and Lean installed. It rebuilds the narrow search table and generated Lean sources, compiles the formal modules with warnings treated as errors, checks their axiom reports, and verifies the two arithmetic covers. The wide cover is included as compressed JSON. Run `python3 check_scan.py scan-radius65536.json.gz` to verify it with Python alone. Run `python3 scan.py --radius 65536` to regenerate it independently.
