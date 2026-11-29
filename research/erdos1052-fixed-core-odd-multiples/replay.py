#!/usr/bin/env python3
"""Replay the integer certificates and rational comparisons independently of Lean."""

from fractions import Fraction
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path
import re


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def weight(p):
    return Fraction(p + 1, p)


def path_cap(p):
    return Fraction(p + 1, p - 1)


def tail(lower):
    return Fraction(3 * (lower + 1), 3 * (lower + 1) - 8)


def verify_certificates():
    source = Path(__file__).with_name("ExponentWindow.lean").read_text()
    rows = {
        int(r): (int(kind), int(d))
        for r, kind, d in re.findall(r"^  \| (\d+) => \((\d+), (\d+)\)$", source, re.M)
    }
    assert rows.keys() == {r for r in range(6, 128) if prime(r)}
    counts = [0, 0, 0]
    for r, (kind, d) in rows.items():
        if kind == 2:
            assert not prime(r + 2)
        candidate = (2 ** r - 1, 2 ** (r + 1) - 3, 2 ** (r + 2) - 7)[kind]
        assert 1 < d < candidate and candidate % d == 0
        counts[kind] += 1
    return counts


def verify_rational_caps():
    values = set(range(32, 4097)) | {2 ** a for a in range(5, 127)}
    for x in values:
        r = 2 * x - 1
        t = 2 * r - 1
        lower = Fraction(x * x, x * x - x + 1)
        assert tail(4 * x - 1) < lower
        assert weight(r) * path_cap(8 * r - 1) * tail(8 * x - 1) < lower
        assert weight(r) * weight(t) * path_cap(8 * t - 1) * tail(32 * x - 1) < lower
    return len(values)


def verify_small_forests():
    primes = [p for p in range(3, 48) if prime(p)]
    total = 0
    valid = 0
    for size in range(len(primes) + 1):
        for support in combinations(primes, size):
            total += 1
            shifts = prod(p + 1 for p in support)
            twopart = shifts & -shifts
            oddpart = shifts // twopart
            supply = prod(support)
            if supply % oddpart:
                continue
            valid += 1
            seed = supply // oddpart
            assert seed * shifts == twopart * supply
            leaves = [p for p in support if (p + 1) & p == 0]
            children = [min((q for q in support if (p + 1) % q == 0), default=None)
                        for p in support]
            visible_children = [q for q in children if q is not None]
            assert len(set(visible_children)) == len(visible_children)
            assert prod(weight(p) for p in support) <= prod(path_cap(p) for p in leaves)
    return total, valid


def verify_examples():
    wall = (3, 7, 11, 13, 19, 37, 79, 109, 157, 313)
    assert all(prime(p) and 625 % p for p in wall)
    assert 2 ** 18 * 625 * prod(wall) == 146361946186458562560000
    assert (2 ** 18 + 1) * 626 * prod(p + 1 for p in wall) == 2 ** 19 * 625 * prod(wall)
    # The known odd multiple 2 -> 6 supplies the test case below the theorem's range.
    first = {3, 5}
    second = {3, 5, 7, 13}
    for a, support in ((2, first), (6, second)):
        assert (2 ** a + 1) * prod(p + 1 for p in support) == 2 ** (a + 1) * prod(support)
    difference = second - first
    assert first < second and min(difference) > 2 ** 2
    seed = (2 ** 6 + 1) // (2 ** 2 + 1)
    assert seed * prod(p + 1 for p in difference) == 2 ** (6 - 2) * prod(difference)


if __name__ == "__main__":
    counts = verify_certificates()
    comparison_inputs = verify_rational_caps()
    candidate_forests, quotient_forests = verify_small_forests()
    verify_examples()
    print(json.dumps({
        "divisor_certificates": sum(counts),
        "certificates_by_chain_position": counts,
        "rational_comparison_inputs": comparison_inputs,
        "enumerated_prime_supports": candidate_forests,
        "exact_quotient_forests": quotient_forests,
        "wall_number": 146361946186458562560000,
        "small_odd_multiple_example": [2, 6],
    }, indent=2))
