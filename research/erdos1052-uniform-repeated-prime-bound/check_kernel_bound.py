"""Exact successor enumeration for the uniform repeated-prime bound."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

LIMIT = 10**12
ERROR = Fraction(6, 10**12)
SMALL_FACTORS = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61)
FERMAT_BASES = (2, 3, 5, 7, 11)


def composite_witness(n):
    for d in SMALL_FACTORS:
        if d < n and n % d == 0:
            return ("factor", d)
    for a in FERMAT_BASES:
        if a < n and pow(a, n - 1, n) != 1:
            return ("Fermat", a)
    return None


def all_subsets(heads):
    for width in range(len(heads) + 1):
        yield from combinations(heads, width)


def check():
    repeated_count = 10**9
    min_base = 5 * 10**11
    assert 2101 * (repeated_count + 3) > 4 * (min_base + 1)
    assert 2 * min_base == LIMIT
    eta = Fraction(4, 2097 * (repeated_count + 3))
    assert Fraction(1, 2**64) + eta / min_base + 3 * eta / (1 - eta) < ERROR
    small_eta = Fraction(repeated_count, 10**21)
    assert Fraction(1, 2**64) + small_eta / 10**21 + 3 * small_eta / (1 - small_eta) < ERROR

    stacks = [((3,), (3,), 4, 3)]
    counts = Counter()
    maximum_cutoff = 0
    maximum_depth = 0
    worst_gap = Fraction(2)
    while stacks:
        prefix, heads, num, den = stacks.pop()
        counts["states"] += 1
        assert counts["states"] <= 10000
        assert prefix == tuple(sorted(set(prefix)))
        assert len(set(heads)) == len(heads)
        exact_heads = tuple(q for q in prefix if all((p+1) % q for p in prefix))
        assert heads == exact_heads
        assert num == prod(p+1 for p in prefix)
        assert den == prod(prefix)
        maximum_depth = max(maximum_depth, len(prefix))
        if num >= 2 * den:
            assert num > 2 * den
            counts["abundance overshoots"] += 1
            continue
        gap = 2 - Fraction(num, den) - 2 * ERROR
        assert gap > 0
        worst_gap = min(worst_gap, gap)
        cutoff = 1 + (4 * len(heads) + 16) / gap
        upper = cutoff.numerator // cutoff.denominator
        assert upper < LIMIT
        maximum_cutoff = max(maximum_cutoff, upper)
        lower = prefix[-1] + 1
        if lower > upper:
            counts["gap cutoffs"] += 1
            continue
        extensions = 0
        for subset in all_subsets(heads):
            odd = prod(subset)
            successor = 2 * odd - 1
            while successor <= upper:
                if successor >= lower:
                    counts["candidate occurrences"] += 1
                    proof = composite_witness(successor)
                    if proof is not None:
                        counts[proof[0] + " exclusions"] += 1
                    else:
                        assert successor not in heads
                        new_heads = tuple(sorted((set(heads) - set(subset)) | {successor}))
                        stacks.append((prefix + (successor,), new_heads,
                                       num * (successor + 1), den * successor))
                        counts["potential extensions"] += 1
                        extensions += 1
                successor = 2 * successor + 1
        if extensions == 0:
            counts["no candidate"] += 1
    print(dict(counts))
    print(f"Largest cutoff {maximum_cutoff}; largest prefix length {maximum_depth}")
    print(f"Smallest residual gap {worst_gap.numerator}/{worst_gap.denominator}")


if __name__ == "__main__":
    check()
