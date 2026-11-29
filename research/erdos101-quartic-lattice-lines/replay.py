#!/usr/bin/env python3
"""Compare pair enumeration with the exact four-root conditions on lattice graphs."""

from collections import defaultdict
from itertools import combinations
import json
from math import comb, gcd, isqrt, prod
from random import Random


def moments(roots):
    return [sum(prod(group) for group in combinations(roots, k)) for k in range(1, 5)]


def evaluate(f, x):
    value = 0
    for coefficient in f:
        value = value * x + coefficient
    return value


def all_lines(f, domain):
    lines = defaultdict(set)
    y = {x: evaluate(f, x) for x in domain}
    for x, z in combinations(domain, 2):
        dx, dy = z - x, y[z] - y[x]
        g = gcd(dx, dy)
        q, p = dx // g, dy // g
        lines[p, q, y[x] * q - p * x].update((x, z))
    return lines


def replay():
    rng = Random(101401)
    domains = (tuple(range(-8, 9)), tuple(x for x in range(-9, 10) if x % 3),
               tuple(range(-12, 14, 2)), tuple(range(-7, 11)))
    by_moments = []
    for domain in domains:
        candidates = defaultdict(set)
        for quad in combinations(domain, 4):
            s1, s2, _, _ = moments(quad)
            candidates[s1, s2].add(quad)
        by_moments.append(candidates)

    forms = {(1, -6, 11, 0, 0), (1, 0, -5, 0, 0), (-2, 0, 10, 7, 9)}
    for quad in combinations(range(-6, 7), 4):
        a = rng.choice((-3, -2, 1, 2, 3))
        s1, s2, _, _ = moments(quad)
        forms.add((a, -a * s1, a * s2, rng.randint(-20, 20), rng.randint(-20, 20)))
    for _ in range(140):
        forms.add((rng.choice((-3, -1, 1, 3)), rng.randrange(-12, 13), rng.randrange(-25, 26), 0, 0))

    stats = dict(forms=len(forms), configurations=0, candidateLines=0, fourPointLines=0,
                 negativeLeadingLines=0, tightRadiusLines=0, maximumLines=0)
    for f in sorted(forms):
        a, b, c, d, e = f
        numerator = 3 * b * b - 8 * a * c
        radius_squared = max(0, numerator // (a * a))
        radius = isqrt(radius_squared)
        for domain, candidates in zip(domains, by_moments, strict=True):
            all_found = all_lines(f, domain)
            observed = set()
            labels = set()
            stats["configurations"] += 1
            stats["candidateLines"] += len(all_found)
            for (p, q, offset), hits in all_found.items():
                assert len(hits) <= 4
                if len(hits) != 4:
                    continue
                roots = tuple(sorted(hits))
                u, v, w, z = roots
                s1, s2, s3, s4 = moments(roots)
                assert a * s1 == -b and a * s2 == c
                assert (p, q, offset) == (d + a * s3, 1, e - a * s4)
                for x in (-17, -3, 0, 9, 21):
                    assert evaluate(f, x) - p * x - offset == a * prod(x - root for root in roots)
                U, V, W = w + z - u - v, v + z - u - w, u + z - v - w
                assert U >= V + 2 >= 4 and V > abs(W)
                assert a * a * (U*U + V*V + W*W) == numerator
                assert U <= radius and numerator >= 20 * a * a
                label = (V - 1, U - 2, W >= 0)
                assert 1 <= label[0] < label[1] <= radius - 2 and label not in labels
                labels.add(label)
                observed.add(roots)
                stats["negativeLeadingLines"] += a < 0
                stats["tightRadiusLines"] += numerator == 20 * a * a
            expected = candidates[-b // a, c // a] if b % a == c % a == 0 else set()
            assert observed == expected
            assert len(observed) <= 2 * comb(max(0, radius - 2), 2)
            stats["fourPointLines"] += len(observed)
            stats["maximumLines"] = max(stats["maximumLines"], len(observed))
    assert all(value > 0 for value in stats.values())
    return stats


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2))
