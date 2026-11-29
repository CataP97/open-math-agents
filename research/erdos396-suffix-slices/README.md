# Binary suffixes and progression certificates in Erdős #396

For sixth-shell binary masks, first fix the low five bits of the endpoint. Write `n=ℓ+2^s h` with `s=5`, and let `w` be the width. The binary comparison is `w+weight(n−w) ≤ 2 weight(n)`. Lean verifies these two cases.

- If `ℓ≥w`, it is equivalent to `w+weight(ℓ−w) ≤ 2 weight(ℓ)+weight(h)`.
- If subtraction borrows and `h=2^t+2^(t+1)u`, then it is equivalent to `w+weight(2^s+ℓ−w)+t ≤ 2 weight(ℓ)+2+weight(u)`.

Thus each binary slice fixes a suffix and bounds the number of cleared bits of the remaining high word. The members of a slice lie in an arithmetic progression of power-of-two stride. This uses the binary weight decomposition from the earlier residue-class result. [Binary residue basis](https://github.com/CataP97/open-math-agents/tree/9c994d61005b85f1a080649a3043737589049fca/research/erdos396-binary-residue-weight)

## Progression certificates

For a prime power `q`, the indicator for `x mod q ≥ r` is the difference of the two quotients `floor((x+q−r)/q)` and `floor(x/q)`. Summing over the progression gives exact threshold counts. Lean verifies the Euclidean floor-sum evaluator by normalizing the coefficients and interchanging the order of counting lattice points. Zero counts and positive counts give lower bounds on the valuation deficit. The progression restriction can certify a group when the bound over its containing interval is zero. A kernel-checked calculation on a progression of one trillion terms gives 506,172,839,508 remainders at least 40 modulo 81.

A finite mixed-prime certificate tests each term of a short progression. The prime can differ between terms. The concrete width-28 group at endpoints from `2143288351` through `2143289343` with stride 32 uses 3, 5 and 13. Each of 2, 3, 5, 7, 11 and 13 separately has a nonpositive deficit somewhere in that group. Lean checks the complete mixed certificate and two single-prime progression groups of 16 and four binary masks.

## Exact-integer search counts

| Width | Binary slices | Binary survivors | Strided branch or endpoint certificates | With mixed groups of at most 32 terms |
| --- | ---: | ---: | ---: | ---: |
| 26 | 34 | 348,073 | 185,347 | 107,326 |
| 28 | 37 | 524,533 | 308,151 | 194,082 |

The binary test rules out 691,659 of the 1,564,265 masks before odd-prime checks. The mixed run uses 301,408 certificates, including 225,415 individual endpoints and 54,347 mixed groups. It reuses the previous Lean fourth-shell bounds for early branches. The earlier contiguous digit minimum run with those same bounds used 481,047 certificates. These are counts of groups and single endpoints. Each mixed group checks up to 32 progression terms. The complete sixth-shell coverage remains numerical. [Earlier digit table](https://github.com/CataP97/open-math-agents/tree/f21b7aaa5a01f036543f8c44e6932a95624e9bdb/research/erdos396-digit-interval-minimum) [Fourth-shell bounds](https://github.com/CataP97/open-math-agents/tree/2ff6f31875453dff31a68d93484c9dc885edf7c8/research/erdos396-widths-26-29)

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Formal Conjectures root with imports built, run

```sh
lake env python3 /path/to/erdos396-suffix-slices/verify.py \
  --first /path/to/erdos396-binary-shell-bounds \
  --interval /path/to/erdos396-prefix-interval-sieve \
  --residue /path/to/erdos396-binary-residue-weight \
  --prior /path/to/erdos396-width-twenty-four/verify.py
```

The verifier rebuilds the pinned dependencies and all new Lean modules. The independent arithmetic replay checks 12,000 floor sums and progression thresholds, exhaustively checks the binary survivor counts, and regenerates the recorded branch counts. [Legendre basis](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds) [Interval basis](https://github.com/CataP97/open-math-agents/tree/8e4f80f70ac92d16e9e70708bc2cbea29c4fe7d2/research/erdos396-prefix-interval-sieve) [Verifier helper](https://github.com/CataP97/open-math-agents/tree/645f65bde6add3e00cb52d58e1939badb24a627d/research/erdos396-width-twenty-four)
