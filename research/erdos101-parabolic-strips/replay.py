#!/usr/bin/env python3
"""Check the strip bounds by reconstructing lines with integer arithmetic."""

from collections import Counter, defaultdict
from itertools import combinations
import json
from math import gcd, isqrt
from random import Random


def lattice(x, height):
    return (x, x * x + height)


def line_equation(p, q):
    x1, y1 = p
    x2, y2 = q
    a, b = y2 - y1, x1 - x2
    divisor = gcd(a, b)
    if a < 0 or (a == 0 and b < 0):
        divisor = -divisor
    a, b = a // divisor, b // divisor
    return a, b, a * x1 + b * y1


def audit(points, bottom, width, counts):
    assert all(bottom <= y - x * x <= bottom + width for x, y in points)
    lines = defaultdict(set)
    for p, q in combinations(points, 2):
        lines[line_equation(p, q)].update((p, q))
    columns = Counter(x for x, _ in points)
    n = len(points)
    max_column = max(columns.values(), default=0)
    short = isqrt(width // 2)
    assert max_column <= width + 1
    counts["pointSets"] += 1
    counts["determinedLines"] += len(lines)

    nonvertical_three = nonvertical_four = vertical_four = exactly_four = 0
    for (_, b, _), members in lines.items():
        xs = sorted(x for x, _ in members)
        exactly_four += len(members) == 4
        if b == 0:
            vertical_four += len(members) >= 4
            continue
        assert len(set(xs)) == len(xs)
        if len(xs) >= 3:
            nonvertical_three += 1
            assert xs[-1] - xs[0] <= width + 1
            assert all((y - x) * (z - y) <= width for x, y, z in combinations(xs, 3))
        if len(xs) >= 4:
            nonvertical_four += 1
            assert min(y - x for x, y in zip(xs, xs[1:])) <= short
    assert nonvertical_three <= n * (width + 1) * max_column
    assert nonvertical_four <= n * short * max_column
    assert 4 * vertical_four <= n
    assert exactly_four <= n * short * max_column + n // 4
    counts["nonverticalAtLeastThree"] += nonvertical_three
    counts["nonverticalAtLeastFour"] += nonvertical_four
    counts["verticalAtLeastFour"] += vertical_four
    counts["exactlyFour"] += exactly_four


def main():
    counts = Counter()
    grid = [lattice(x, h) for x in range(-1, 3) for h in range(-1, 2)]
    for mask in range(1 << len(grid)):
        audit([p for i, p in enumerate(grid) if (mask >> i) & 1], -1, 2, counts)

    rng = Random(101)
    for _ in range(300):
        bottom = rng.randint(-30, 10)
        width = rng.randint(0, 30)
        possibilities = [lattice(x, h) for x in range(-6, 8)
                         for h in range(bottom, bottom + width + 1)]
        audit(rng.sample(possibilities, rng.randrange(min(45, len(possibilities)) + 1)),
              bottom, width, counts)

    for width in range(2, 102):
        pts = [(x, (width + 1) * x) for x in (0, 1, width, width + 1)]
        assert {y - x * x for x, y in pts} == {0, width}
        assert pts[-1][0] - pts[0][0] == width + 1
        audit(pts, 0, width, counts)

    for step in range(1, 101):
        pts = [(x, 3 * step * x) for x in (0, step, 2 * step, 3 * step)]
        width = 2 * step**2
        assert {y - x * x for x, y in pts} == {0, width}
        assert min(q[0] - p[0] for p, q in combinations(pts, 2)) == isqrt(width // 2)
        audit(pts, 0, width, counts)

    print(json.dumps(dict(sorted(counts.items())), indent=2))


if __name__ == "__main__":
    main()
