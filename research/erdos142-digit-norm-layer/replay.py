#!/usr/bin/env python3
"""Verify the finite inequalities used for the normalized digit-product family."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import re

BASE = 401
TOP = 199
NORM_DIGIT_MAX = 200
START_DEPTH = 15


def alphabet():
    source = Path(__file__).with_name("DigitProducts.lean").read_text()
    match = re.search(r"def sampleDigits : Finset ℕ :=\s*\{([^}]+)\}", source)
    assert match is not None
    return tuple(int(value.strip()) - 1 for value in match[1].split(","))


def interval_length(depth):
    return 1 + TOP * (BASE**depth - 1) // (BASE - 1)


def interval_margin(points, n):
    assert points[0] == 1 and points[-1] == n
    size = len(points)
    cube = size**3
    smallest = n * cube
    for i, first in enumerate(points):
        for j in range(i, size):
            if i == 0 and j == size - 1:
                continue
            surplus = (points[j] - first + 1) * cube - n * (j - i + 1)**3
            if surplus < smallest:
                smallest = surplus
    assert smallest > 0
    return smallest


def norm(value, depth):
    result = 0
    for _ in range(depth):
        value, digit = divmod(value, BASE)
        result += digit * digit
    assert value == 0
    return result


def check_small_depth(depth, digits, oriented, sums):
    points = tuple(sorted(
        1 + sum(digit * BASE**i for i, digit in enumerate(vector))
        for vector in product(digits, repeat=depth)
    ))
    members = set(points)
    n = interval_length(depth)
    size = len(digits)**depth
    assert len(points) == len(members) == size
    weights = {x: norm(x, depth) for x in points}
    count = 0
    for x, y in combinations(points, 2):
        z = 2 * y - x
        if z in members:
            assert 2 * z - y not in members
            assert weights[x] != weights[y] or weights[y] != weights[z]
            count += 1
    assert count == (oriented**depth - size) // 2 > n
    sumset_size = len({x + y for x in points for y in points})
    assert sumset_size == sums**depth
    assert n * size < sumset_size**2
    return {
        "depth": depth,
        "points": size,
        "intervalLength": n,
        "properTriples": count,
        "sumsetSize": sumset_size,
        "minimumIntervalMargin": interval_margin(points, n),
        "largestNormLayer": max(Counter(weights.values()).values()),
    }


def main():
    digits = alphabet()
    size = len(digits)
    assert size == 58 and tuple(sorted(set(digits))) == digits
    assert digits[0] == 0 and digits[-1] == TOP
    assert 2 * NORM_DIGIT_MAX < BASE
    assert size <= BASE < size**3 and 2 * TOP < BASE - 1
    assert 3 * 2 < size

    quantile_margins = []
    block_margins = []
    for i, x in enumerate(digits):
        quantile_margins.extend((
            2 * TOP * i - size * x,
            2 * TOP * (size - 1 - i) - size * (TOP - x),
        ))
        for j in range(i + 1, size):
            y = digits[j]
            if i == 0 and j == size - 1:
                continue
            block_margins.append(
                size**3 * (2 * (y - x) - 1) - 2 * (TOP + 1) * (j - i + 1)**3
            )
    assert min(quantile_margins) == 0
    assert min(block_margins) > 0

    members = set(digits)
    triples = [(x, y, 2 * y - x) for x, y in combinations(digits, 2) if 2 * y - x in members]
    assert len(triples) == 203
    assert all(2 * z - y not in members for _, y, z in triples)
    oriented = size + 2 * len(triples)
    sums = len({x + y for x in digits for y in digits})
    assert oriented - size > BASE
    assert BASE * size < sums**2

    cutoff_cost = (START_DEPTH * NORM_DIGIT_MAX**2 + 1)**2 * size**START_DEPTH
    assert cutoff_cost <= interval_length(START_DEPTH)
    assert (BASE - 4 * size) * (TOP + 1) >= BASE - TOP - 1
    assert 4 * size < BASE
    result = {
        "base": BASE,
        "maximumUntranslatedDigit": TOP,
        "alphabetSize": size,
        "orientedMidpoints": oriented,
        "alphabetSumsetSize": sums,
        "quantileChecks": len(quantile_margins),
        "betweenBlockChecks": len(block_margins),
        "minimumBlockMargin": min(block_margins),
        "verifiedBudgetFromDepth": START_DEPTH,
        "cutoffBudgetLeft": cutoff_cost,
        "cutoffIntervalLength": interval_length(START_DEPTH),
        "enumeratedExamples": [check_small_depth(d, digits, oriented, sums) for d in (1, 2)],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
