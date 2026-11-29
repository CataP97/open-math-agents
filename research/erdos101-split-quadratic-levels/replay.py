#!/usr/bin/env python3
"""Check all rich lines in small complete sets on pairs of split quadratic levels."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, prod
import json

FORMS = (
    (1, 0, 0, 1),
    (1, 1, 1, -1),
    (2, 1, 1, 1),
    (-1, 2, 1, 1),
    (2, 0, 0, 3),
    (1, 3, -2, 1),
    (1, 4, 0, -1),
    (-2, 1, 2, 1),
)


@lru_cache(maxsize=None)
def divisors(n):
    return sorted({factor for d in range(1, isqrt(n) + 1) if n % d == 0
                   for factor in (d, n // d)})


def four_factor_count(n):
    by_divisor = sum(len(divisors(n // a // b)) for a in divisors(n) for b in divisors(n // a))
    residue = n
    exponents = []
    for p in range(2, isqrt(n) + 1):
        if p * p > residue:
            break
        e = 0
        while residue % p == 0:
            residue //= p
            e += 1
        if e:
            exponents.append(e)
    if residue > 1:
        exponents.append(1)
    assert by_divisor == prod(comb(e + 3, 3) for e in exponents)
    return by_divisor


def components(f, point):
    a, b, c, d = f
    x, y = point
    return a * x + b * y, c * x + d * y


def level_points(f, value):
    a, b, c, d = f
    determinant = a * d - b * c
    points = set()
    for magnitude in divisors(abs(value)):
        for first in (-magnitude, magnitude):
            second = value // first
            x, y = d * first - b * second, a * second - c * first
            if x % determinant == y % determinant == 0:
                point = (x // determinant, y // determinant)
                assert prod(components(f, point)) == value
                points.add(point)
    return points


def lines(points):
    hits = defaultdict(set)
    for p, q in combinations(sorted(points), 2):
        dx, dy = q[0] - p[0], q[1] - p[1]
        scale = gcd(dx, dy)
        vx, vy = dx // scale, dy // scale
        offset = p[0] * vy - p[1] * vx
        hits[vx, vy, offset].update((p, q))
    return hits


def certify_line(f, low, high, line, hits):
    a, b, c, d = f
    dx, dy, offset = line
    first, second = components(f, (dx, dy))
    assert first and second
    if first < 0:
        first, second = -first, -second
        dx, dy, offset = -dx, -dy, -offset
    dot = lambda p: p[0] * dx + p[1] * dy
    p, q, r, s = sorted(hits, key=dot)
    projections = [dot(q) - dot(p), dot(r) - dot(q), dot(s) - dot(r)]
    norm_squared = dx * dx + dy * dy
    assert all(delta > 0 and delta % norm_squared == 0 for delta in projections)
    near, inner, other = [delta // norm_squared for delta in projections]
    assert near == other
    leading = first * second
    assert high - low == abs(leading) * near * (near + inner)
    outer = high if leading > 0 else low
    assert [prod(components(f, x)) for x in (p, q, r, s)] == [outer, low + high - outer,
                                                             low + high - outer, outer]
    assert -(a * d - b * c) ** 2 * offset**2 == 4 * leading * outer - leading**2 * (2 * near + inner)**2
    return (first, abs(second), near, second >= 0, offset >= 0), leading, offset


def main():
    mag = set(range(1, 37)) | {40, 42, 48, 54, 56, 60, 63, 64, 72, 81, 96, 100, 120, 144}
    values = sorted(mag | {-x for x in mag})
    stats = dict(forms=len(FORMS), configurations=0, candidateLines=0, richLines=0,
                 negativeDirection=0, positiveDirection=0, nonzeroOffset=0, mixedLevels=0)
    for index, form in enumerate(FORMS):
        points = {value: level_points(form, value) for value in values}
        for low, high in combinations(values, 2):
            if (low * 41 + high * 23 + index) % 5 and (low, high) not in {(4, 6), (1, 4), (-2, 4), (-4, -1)}:
                continue
            observed = lines(points[low] | points[high])
            labels = set()
            stats["configurations"] += 1
            stats["candidateLines"] += len(observed)
            for line, hits in observed.items():
                assert len(hits) <= 4
                if len(hits) != 4:
                    continue
                label, leading, offset = certify_line(form, low, high, line, hits)
                assert label not in labels
                labels.add(label)
                stats["richLines"] += 1
                stats["positiveDirection" if leading > 0 else "negativeDirection"] += 1
                stats["nonzeroOffset"] += offset != 0
                stats["mixedLevels"] += low < 0 < high
            assert len(labels) <= 2 * four_factor_count(high - low)
    assert all(n > 0 for n in stats.values())
    print(json.dumps(stats, indent=2))


if __name__ == "__main__":
    main()
