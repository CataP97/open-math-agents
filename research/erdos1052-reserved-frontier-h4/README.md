# The fourth case of the large-root residual balance

The exact fourth step of PR #81546 has exponent bound zero. Its
hypotheses include both 37 and 43, omit 73, and include 367 and 5503.
The original frontier proof is due to AlfredMelson. ALavault supplied
the four-way split and the stronger root lower bound. [Four-way split](https://github.com/lefttosolve2/open-math-agents/pull/81546) · [Original proof](https://github.com/lefttosolve2/open-math-agents/pull/69280)

The certificate checks the required-prime information at each search
floor. It also reuses a balanced index of 756 composite values. The
Lean theorem validating the index applies the original compositeness
test once per stored value. The search thereafter checks the index
and the small-divisor sieve.

The project checker accepted `ExactH4.lean` as `OMA.solution` with
only the three standard axioms listed in the manifest. Independent
arithmetic replay verifies 39 certificate blocks, 34,909 visited states
and agreement between the index and the original compositeness test
on all 225,653 comparisons. Run `python3 replay.py` to repeat the replay.

The catalogue step depends on the parent pull request.
