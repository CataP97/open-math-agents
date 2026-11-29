#!/usr/bin/env python3
"""Check the near-pair bound by reconstructing lines in rational coordinates."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json
from random import Random


def mark(x, level, curvature, quartic):
    return x, curvature * x**2 + quartic * x**4 + level


def equation(p, q):
    if p[0] == q[0]:
        return "vertical", p[0]
    m = (q[1] - p[1]) / (q[0] - p[0])
    return m, p[1] - m * p[0]


def audit(points, curvature, quartic, low, width, totals):
    assert all(low <= y - curvature * x**2 - quartic * x**4 <= low + width
               for x, y in points)
    lines = defaultdict(set)
    near = 0
    for p, q in combinations(points, 2):
        lines[equation(p, q)].update((p, q))
        dx = q[0] - p[0]
        near += dx != 0 and 2 * curvature * dx**2 <= width

    exactly_four = 0
    vertical_four = 0
    for (kind, _), marks in lines.items():
        exactly_four += len(marks) == 4
        if kind == "vertical":
            vertical_four += len(marks) == 4
            continue
        xs = sorted(x for x, _ in marks)
        assert len(xs) == len(set(xs))
        assert all(curvature * (y - x) * (z - y) <= width
                   for x, y, z in combinations(xs, 3))
        if len(xs) >= 4:
            closest = min(y - x for x, y in zip(xs, xs[1:]))
            assert 2 * curvature * closest**2 <= width

    assert 4 * vertical_four <= len(points)
    assert exactly_four <= near + vertical_four
    assert exactly_four <= near + len(points) // 4
    totals["configurations"] += 1
    totals["determinedLines"] += len(lines)
    totals["exactFourLines"] += exactly_four
    totals["nearPairs"] += near


def main():
    totals = Counter()
    for curvature, quartic in ((Q(1, 2), Q(0)), (Q(3, 4), Q(1, 8))):
        grid = [mark(Q(i, 2), Q(j, 3), curvature, quartic)
                for i in (-3, -1, 1, 3) for j in (0, 1, 2)]
        for mask in range(1 << len(grid)):
            audit([point for index, point in enumerate(grid) if mask & (1 << index)],
                  curvature, quartic, Q(0), Q(2, 3), totals)

    rng = Random(101)
    for _ in range(400):
        curvature = Q(rng.randrange(1, 10), rng.randrange(1, 8))
        quartic = Q(rng.randrange(8), 10)
        low = Q(rng.randrange(-12, 12), 8)
        D = Q(rng.randrange(21), 4)
        pool = [mark(Q(i, 5), low + D * Q(j, 4), curvature, quartic)
                for i in range(-6, 9) for j in range(5)]
        marks = rng.sample(sorted(set(pool)), rng.randrange(16))
        audit(marks, curvature, quartic, low, D, totals)

    for curvature in (Q(1, 4), Q(1), Q(7, 3)):
        for scale in range(1, 31):
            spacing = Q(scale, 7)
            x0, low = Q(-2, 11), Q(3, 13)
            slope = curvature * (2 * x0 + 3 * spacing)
            intercept = low + curvature * x0**2 - slope * x0
            marks = [(x0 + i * spacing, slope * (x0 + i * spacing) + intercept) for i in range(4)]
            D = 2 * curvature * spacing**2
            assert {y - curvature * x**2 for x, y in marks} == {low, low + D}
            assert min(q[0] - p[0] for p, q in combinations(marks, 2)) == spacing
            audit(marks, curvature, Q(0), low, D, totals)

    print(json.dumps(dict(sorted(totals.items())), indent=2))


if __name__ == "__main__":
    main()
