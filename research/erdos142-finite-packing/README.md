# Finite packing bounds for Erdős #142

Here (r_k(N)) is the definition in Formal Conjectures for an arithmetic-progression-free subset of ({1,ldots,N}). Lean checks the following claims for (kge2).

- Every full block of length (k) forces a different omission, so (r_k(N)le N-lfloor N/kfloor).
- This is exact whenever every admissible difference (d) is coprime to (k). The condition holds for prime (k) throughout (Nle k(k-1)). Removing multiples of (k) hits each progression because the first (k) terms then run through every residue.
- At (N=tk+1) with (tge k-1), there must be at least (t+1) omissions. A missing element of (1,1+k,ldots,1+(k-1)k) leaves two intervals whose lengths are multiples of (k).
- For prime (k), (r_k(k(k-1)+1)=k(k-1)+1-k=(k-1)^2). Deleting the (k) elements congruent to 1 modulo (k) also hits the newly admissible step (k).

The prime boundary agrees with the mixed van der Waerden numbers in Corollary 2.6 of Maran, Reddy, Sharma and Tripathi. The Lean proof works with the exact upstream (r_k(N)) definition. [A Class of Mixed Van der Waerden Numbers](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

The ordered omission lemma also handles (N=tk+s). If a progression-free set omits (j_i k+i) for (1le ile s) with (0le j_1lecdotsle j_sle t), then its complement contains at least (t+s) elements. Each interval between consecutive selected omissions has length divisible by (k). In particular, at (N=k(k-1)+3), any proposed set larger than ((k-1)^2) cannot have such an ordered choice of omissions in the first three columns. The general three-column upper bound and the asymptotic formula remain open here.

## Verification

Run `python3 verify.py --fc /path/to/formal-conjectures` with the pinned checkout, its Mathlib cache and Lean available. The verifier recompiles the source with warnings treated as errors and checks the axiom reports. The independent Python replay enumerates 152 optimal transversals, over 75,000 progressions at prime thresholds and 11,921 ordered column configurations.
