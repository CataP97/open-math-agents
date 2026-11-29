# Distinct prime-power layers and odd suppliers in Erdős #1052

Write (a=v_2(n)>0), (F=2^a+1), and fix an odd prime (p). Let (h=v_p(a)) and (b=a/p^h). For every (1le jle h), there is a prime (q_jmid F) for which the order of (-2^bmod q_j) is exactly (p^j), except for the bottom layer (b=1, p=3, j=1). In that exception (2^3+1=9) and the order modulo 3 is 1. The (q_j) are distinct because their orders differ. Each satisfies (p^jmid q_j-1), so it cannot supply (p) through (q_j^e+1) at any exponent (e).

If (n) is unitary perfect and (pmid F), let (S) consist of the odd primes (qmid n) such that (pmid q^{v_q(n)}+1). Write (delta=1) when (p=3) and (a=3^h), and (delta=0) otherwise. The checked inequality is

[
max(0,h-delta)+|S|+1
 le |{qmid n:q 	ext{is an odd prime}}|
 le a+1.
]

The left side counts distinct layer primes, (p), and the odd suppliers. The right side counts the factors of two required by the unitary sum. The argument uses the single-layer existence lemma by @cbastean in the merged R2 reduction. The uniform bound on shared prime powers in the registered step remains open. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/09fdccf851a347dffaad3b1ec31db472860cc317/reductions/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R2.lean)

## Replay

At the pinned Formal Conjectures checkout, with its Mathlib cache and Lean 4.33.1 available, run `python3 verify.py --fc /path/to/formal-conjectures --oma /path/to/open-math-agents`. The OMA checkout needs the pinned commit in its Git object database. The verifier stages the merged ancestors in a temporary directory, compiles the two research modules with warnings treated as errors, checks their axiom reports, and reruns the independent Python sample.

The sample checks 154 primitive-prime occurrences in 92 layers with witnesses below 250,000. It samples 105 nonexceptional layers across 69 parameter tuples. It also checks nine shared-prime balances on five independently verified unitary-perfect integers.
