#!/usr/bin/env python3
"""Compare direct line enumeration with the Pell packet classification."""

from collections import defaultdict
from itertools import combinations
import json
from math import gcd, isqrt
import random


def lattice_level(radius, level):
    points = set()
    for y in range(-radius, radius + 1):
        x2 = 2*y*y + level
        x = isqrt(x2)
        if x*x == x2 and x <= radius:
            points.update(((x, y), (-x, y)))
    return points


def line(a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    scale = gcd(dx, dy)
    normal = dy // scale, -dx // scale
    if normal < (0, 0):
        normal = -normal[0], -normal[1]
    return *normal, normal[0]*a[0] + normal[1]*a[1]


def expected_lines(points):
    answers = set()
    for x, y in points:
        if x*x - 2*y*y != 1:
            continue
        packet = {(t*x, t*y) for t in (-2, -1, 1, 2)}
        if packet <= points:
            answers.add(line((-x, -y), (x, y)))
    return answers


def enumerate_lines(points):
    supports = defaultdict(set)
    for p, q in combinations(sorted(points), 2):
        supports[line(p, q)].update((p, q))
    assert all(len(marks) <= 4 for marks in supports.values())
    return {key for key, marks in supports.items() if len(marks) == 4}


def replay_prime_gaps():
    all_gaps = (2, 3, 5, 7, 11, 13, 17, 19)
    cases = (
        ((2, 0, -5), all_gaps), ((3, 5, -10), all_gaps),
        ((7, -5, -15), all_gaps), ((8, 10, -5), all_gaps),
        ((1, 0, -2), (2,)), ((2, 2, 3), (2,)), ((1, 2, -3), (2,)),
    )
    results = []
    for (a, b, c), gaps in cases:
        by_level = defaultdict(set)
        for x in range(-36, 37):
            for y in range(-36, 37):
                value = a*x*x + b*x*y + c*y*y
                if value and -100 <= value <= 100:
                    by_level[value].add((x, y))
        checked = marked = 0
        for first in range(-100, 101):
            for gap in gaps:
                second = first + gap
                if second > 100 or first == 0 or second == 0:
                    continue
                points = by_level[first] | by_level[second]
                assert not enumerate_lines(points)
                checked += 1
                marked += len(points) >= 4
        results.append({"form": (a, b, c), "gaps": gaps, "configurations": checked,
                        "atLeastFourMarks": marked})
    return results


def main():
    radii = (0, 1, 2, 5, 6, 33, 34, 100, 197, 198, 1153, 1154, 5000, 10000, 100000)
    rng = random.Random(101)
    rows = []
    for radius in radii:
        full = lattice_level(radius, 1) | lattice_level(radius, 4)
        subsamples = [full] + [
            {p for p in sorted(full) if rng.randrange(6) <= threshold}
            for _ in range(20) for threshold in (2, 3, 4)
        ]
        rich_total = saturates = 0
        for points in subsamples:
            direct = enumerate_lines(points)
            assert direct == expected_lines(points)
            assert all(offset == 0 for _, _, offset in direct)
            assert 4*len(direct) <= len(points)
            rich_total += len(direct)
            saturates += bool(points) and 4*len(direct) == len(points)
        rows.append({"height": radius, "marks": len(full), "fullLines": len(enumerate_lines(full)),
                     "configurations": len(subsamples), "richLines": rich_total, "saturates": saturates})
    print(json.dumps({"pell": rows, "primeGaps": replay_prime_gaps()}, indent=2))


if __name__ == "__main__":
    main()
