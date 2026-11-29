# Terminal budgets for the fixed-core unitary-perfect problem

This develops the compactness observation in desk note #238004 for
the fixed-core semiprime branch of
[merged reduction #43336](https://github.com/lefttosolve2/open-math-agents/pull/43336).
It uses the same balance equation with fixed (c) and (b=2^a c),
[
uprod_{qin S}(q+1)=2bprod_{qin S}q,
]
where (S) consists of distinct odd primes that do not divide (b).
The lemmas apply to every (u) satisfying this equality.

## Terminals and dyadic shells

Give a prime (pin S) an upward parent (qin S) when
(pmid q+1). There is at most one such parent, since two
successors containing (p) would give (p^2) on the left.
The right has a single copy of (p). Every edge satisfies
(2(p-1)le q-1). Thus two vertices in ((A,2A]) cannot
share a terminal descendant: if they did, they would lie on
one upward path, where successive shifted sizes at least double.

A terminal has no child in (S). The product of the odd parts
of its successor, over all terminals in any cutoff, divides
(c). Indeed, that product divides the left side of the balance,
is odd, and is coprime to the simple-prime product on the right.
A terminal with nontrivial odd part consumes at least one of
the (Omega(c)) available prime factors counted with multiplicity.
Each other terminal is a Mersenne prime (2^k-1), with (k) prime.
There are at most (pi(lfloorlog_2(U+1)floor)) of these
up to (U). Consequently
[
|Scap(A,2A]|le pi(lfloorlog_2(2A+1)floor)+Omega(c).
]

There is a stronger bound for the exact-semiprime shifts.
For (Dge1), let (Q_{A,D}) consist of (qin Scap(A,2A])
whose successor has odd part (pr) with distinct (p,rin S)
and (min(p,r)ge D). Its two children are at most
(U=lfloor(2A+1)/(2D)floor), because (2prle q+1).
They have separate terminal descendants below (U).
Different vertices of the shell cannot reuse a terminal, so
[
2|Q_{A,D}|le pi(lfloorlog_2(U+1)floor)+Omega(c).
]
This includes the off-seed shifts in the registered branch.

## Uniform tail

Put (K=pi(lfloorlog_2(2A+1)floor)+Omega(c)) for (Age1).
At shell ((2^jA,2^{j+1}A]) the cardinality bound is at most
(K+j). The finite geometric sum of the reciprocal bounds gives
[
sum_{substack{qin S\ q>A}}rac1qle rac{2(K+1)}A,qquad
prod_{substack{qin S\ q>A}}left(1+rac1qight)
le exp!left(rac{2(K+1)}Aight).
]
The bound is uniform in (a), (u), and (S). It gives explicit
tail control for the diagonal limit in #238004. The uniform
cutoff on the smaller prime of a large semiprime pair remains open.

## Verification

Use Lean 4.33.1 with the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Set `proof_dir` to the absolute directory containing these sources
and run from that checkout.

```sh
for module in DyadicForest BalanceForest TailBound SemiprimeShell; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

The independent verifier checked 1,246 balance equations,
17,444 shells and reciprocal tails, and 122,108 semiprime
constraints including 22 nonempty cases. It covers five classical
unitary perfect numbers and synthetic balance equations.
