#!/usr/bin/env python3
"""Measure how many sixth-shell masks can share one uniform obstruction."""

from collections import Counter
from functools import cache
import json
from math import comb

SMALL_ODD = (3, 5, 7, 11, 13)


@cache
def size(bits, slack):
    return sum(comb(bits, j) for j in range(min(bits, slack) + 1))


def p_rules(p, width, endpoint):
    instructions = []
    q = p
    while q <= 2 * endpoint:
        full, residue = divmod(width, q)
        instructions.append((q, full, residue, (q + 1) // 2))
        q *= p
    return instructions


def lower_deficit(lo, hi, rules):
    value = 0
    for q, full, residue, midpoint in rules:
        u, upper_r = divmod(hi, q)
        largest = upper_r if lo // q == u else q - 1
        value += full + (largest < residue) - (largest >= midpoint)
    return value


def scan(width):
    slack = 6
    bits = width - width.bit_count() + slack
    top = (1 << bits) - 1
    rules = {p: p_rules(p, width, top) for p in SMALL_ODD}
    leaves = Counter()
    nodes = Counter()
    largest_odd = {}

    def record(p, b, s):
        leaves[p] += size(b, s)
        nodes[p] += 1

    def visit(b, s, n):
        if 2 * n.bit_count() < width + (n - width).bit_count():
            record("2", b, s)
            return
        if b == 0 or s == 0:
            leaves["individual"] += 1
            return
        lo = n - ((1 << b) - (1 << max(0, b - s)))
        assert lo >= width
        for p, scales in rules.items():
            lower = lower_deficit(lo, n, scales)
            if lower > 0:
                record(str(p), b, s)
                covered = size(b, s)
                if covered > largest_odd.get("masks", 0):
                    largest_odd.update({
                        "prime": p, "lo": lo, "endpoint": n, "bits": b, "slack": s,
                        "fuel": len(scales) + 1, "lowerDeficit": lower, "masks": covered,
                    })
                return
        visit(b - 1, s, n)
        visit(b - 1, s - 1, n - (1 << (b - 1)))

    visit(bits, slack, top)
    assert sum(leaves.values()) == size(bits, slack)
    return {
        "width": width, "masks": size(bits, slack), "obstructedByPrime": dict(leaves),
        "certificateNodes": dict(nodes), "remainingIndividual": leaves["individual"],
        "certificateSavings": size(bits, slack) - leaves["individual"] - sum(nodes.values()),
        "largestOddPrimeGroup": largest_odd,
    }


if __name__ == "__main__":
    print(json.dumps([scan(w) for w in (26, 28)], indent=2))
