#!/usr/bin/env python3
"""Replay finite checks for equality in the arithmetic-progression packing bound."""

import json
from itertools import combinations_with_replacement, product
from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def progressions(k, n):
    return [
        sum(1 << (a + i * step - 1) for i in range(k))
        for step in range(1, (n - 1) // (k - 1) + 1)
        for a in range(1, n - (k - 1) * step + 1)
    ]


def exhaust(k, exhaustive):
    n = k * (k - 1)
    rows = k - 1
    aps = progressions(k, n)
    candidates = (
        product(range(1, k + 1), repeat=rows)
        if exhaustive
        else (tuple(reversed(xs)) for xs in combinations_with_replacement(range(1, k + 1), rows))
    )
    tested = 0
    solutions = set()
    for offsets in candidates:
        tested += 1
        holes = tuple(i * k + c for i, c in enumerate(offsets))
        mask = sum(1 << (h - 1) for h in holes)
        if all(ap & mask for ap in aps):
            assert all(b - a in (1, k) for a, b in zip(holes, holes[1:]))
            solutions.add(holes)
    expected = {tuple(i * k + c for i in range(rows)) for c in range(1, k + 1)} if is_prime(k) else set()
    if k == 3:
        expected.add((3, 4))
    assert solutions == expected
    return dict(k=k, n=n, progressions=len(aps), candidates=tested, solutions=len(solutions),
                all_row_offsets=exhaustive)


def check_switches():
    count = 0
    for k in range(5, 206, 2):
        middle = (k - 1) // 2
        for s in range(1, k - 1):
            start = 1 if s < middle else k + 1 if s == middle else 2 * (k - 1)
            omitted = {j * k for j in range(1, s + 1)}
            omitted.update(j * k + 1 for j in range(s, k - 1))
            terms = [start + i * (k - 2) for i in range(k)]
            assert 1 <= min(terms) <= max(terms) <= k * (k - 1)
            assert not (set(terms) & omitted)
            count += 1
    return count


print(json.dumps({
    "packing_equality": [exhaust(k, k <= 7) for k in range(2, 11)],
    "switch_witnesses": check_switches(),
    "length_three_example": {"present": [1, 2, 5, 6], "omitted": [3, 4]},
}, indent=2))
