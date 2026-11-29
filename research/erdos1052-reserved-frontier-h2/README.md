# The second case of the large-root residual balance

The exact second step of [the four-way split](https://github.com/lefttosolve2/open-math-agents/pull/81546)
has bound zero. It includes 37 and 43, with either 73 present or both
73 and 367 absent. AlfredMelson supplied the
[original frontier proof](https://github.com/lefttosolve2/open-math-agents/pull/69280).
ALavault supplied the stronger root floor and the split.

The certificate tracks required-prime information at each search floor.
Lean proves that each of the 891 values in a balanced index passes
the original compositeness predicate. The search uses that index
and the small-divisor sieve.

The project checker accepted `ExactH2.lean` as `OMA.solution`.
The independent arithmetic replay verifies 63 certificate blocks,
52,558 visited states and agreement between the index and the
original test on all 298,036 comparisons. Run `python3 replay.py`
to repeat the arithmetic replay.

The catalogue step depends on the parent pull request.
