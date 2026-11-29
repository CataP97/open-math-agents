#!/usr/bin/env python3
"""Check point-deletion loss and equality cases on explicit lattice configurations."""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from random import Random
import json


def exactly_four(points):
    hits = defaultdict(set)
    for p, q in combinations(sorted(points), 2):
        dx, dy = q[0] - p[0], q[1] - p[1]
        divisor = gcd(dx, dy)
        u, v = dx // divisor, dy // divisor
        hits[u, v, v * p[0] - u * p[1]].update((p, q))
    return [group for group in hits.values() if len(group) == 4]


def check(points, retained):
    assert retained <= points
    early, late = exactly_four(points), exactly_four(retained)
    per_point = Counter(p for line in early for p in line)
    if points:
        assert max(per_point.values(), default=0) <= (len(points) - 1) // 3
    upper = len(late) + len(points - retained) * (max(0, len(points) - 1) // 3)
    assert len(early) <= upper
    return len(early), len(late), len(early) == upper


def main():
    rng = Random(101396)
    lattice = [(x, y) for x in range(-6, 7) for y in range(-6, 7)]
    stats = Counter(configurations=0, before=0, after=0, equalities=0, centreDeletions=0)
    for _ in range(480):
        points = set(rng.sample(lattice, rng.randrange(60)))
        retained = {p for p in sorted(points) if rng.randrange(5)}
        before, after, equal = check(points, retained)
        stats.update(configurations=1, before=before, after=after, equalities=int(equal))
    for m in range(1, 25):
        retained = set()
        for slope in range(1, m + 1):
            for t in rng.sample(range(10000, 1_000_000), 3):
                retained.add((t, slope * t))
        before, after, equal = check(retained | {(0, 0)}, retained)
        assert before == m and after == 0 and equal
        stats.update(configurations=1, before=before, after=after, equalities=1, centreDeletions=1)
    print(json.dumps(dict(stats), indent=2))


if __name__ == "__main__":
    main()
