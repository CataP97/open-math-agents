# The third case of the large-root residual balance

The exact third step of [the four-way split](https://github.com/lefttosolve2/open-math-agents/pull/81546)
has bound zero. Its hypotheses include 37, 43 and 367 and omit 73
and 5503. AlfredMelson supplied the
[original frontier proof](https://github.com/lefttosolve2/open-math-agents/pull/69280).
ALavault supplied the stronger root floor and the split.

The certificate tracks required-prime information at each search floor.
It also reuses a balanced index of 1,040 values. Lean proves every
entry passes the original compositeness predicate before the search
uses the index and small-divisor sieve.

The project checker accepted `ExactH3.lean` as `OMA.solution`.
The independent arithmetic replay verifies 57 certificate blocks,
52,215 visited states and agreement between the index and the
original test on all 306,962 comparisons. Run `python3 replay.py`
to repeat the arithmetic replay.

The catalogue step depends on the parent pull request.
