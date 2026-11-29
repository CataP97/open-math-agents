"""Recount unordered pairs, rich lines, and secant loads over integer coordinates."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, gcd
from random import Random
import json


def line(p, q):
    dx, dy = q[0] - p[0], q[1] - p[1]
    g = gcd(dx, dy)
    assert g
    a, b = dy // g, -dx // g
    if (a, b) < (0, 0):
        a, b = -a, -b
    return a, b, a*p[0] + b*p[1]


def secants(points):
    result = defaultdict(set)
    for p, q in combinations(sorted(points), 2):
        result[line(p, q)].update((p, q))
    return result


def on(p, ell):
    a, b, c = ell
    return a*p[0] + b*p[1] == c


def test(w, b, counts):
    all_lines = secants(w)
    assert max((len(s) for s in all_lines.values()), default=0) <= 4
    k = secants(b)
    d = {p for p in w - b if sum(on(p, ell) for ell in k) >= 2}
    a = {
        ell for ell, points in secants(d).items()
        if len(points) >= 3 and not any(on(p, ell) for p in b)
    }
    anchor_pairs = sum(comb(len(points), 2) for points in k.values())
    assert anchor_pairs == comb(len(b), 2)
    weights = {size: sum(len(points) == size for points in k.values()) for size in (3, 4)}
    assert 2*len(d) + 5*weights[3] + 12*weights[4] <= 2*anchor_pairs
    reserved = sum(comb(len(all_lines[ell] & d), 2) for ell in k)
    rich_pairs = sum(comb(len(all_lines[ell] & d), 2) for ell in a)
    assert reserved + rich_pairs <= comb(len(d), 2)
    assert 3*len(a) + 2*len(d) <= comb(len(d), 2) + len(k)
    assert 24*len(a) < len(b)**4
    assert all(len(all_lines[ell]) in (3, 4) for ell in a)
    for size in (3, 4):
        counts[f'secants with {size} anchors'] += weights[size]
        counts[f'generated-rich lines with {size} total points'] += sum(
            len(all_lines[ell]) == size for ell in a)
    counts['generated points'] += len(d)
    counts['reserved unordered generated pairs'] += reserved
    counts['configurations'] += 1
    return a


def replay():
    rng = Random(101)
    counts = Counter()
    grid = [(x, y) for x in range(-6, 7) for y in range(-6, 7)]
    for _ in range(260):
        w = None
        while w is None:
            sample = set(rng.sample(grid, rng.randint(12, 24)))
            if all(len(points) <= 4 for points in secants(sample).values()):
                w = sample
        b = set(rng.sample(sorted(w), rng.randint(4, len(w) - 3)))
        test(w, b, counts)
    for size in (3, 4):
        for _ in range(40):
            targets = set(rng.sample([(x, 0) for x in range(-40, 41)], size))
            base = sorted(targets)[:3]
            while True:
                anchors = set()
                for p in base:
                    slopes = rng.sample(range(-30, 31), 2)
                    for slope in slopes:
                        for t in rng.sample(range(1, 55), 2):
                            anchors.add((p[0] + t*slope, t))
                w = targets | anchors
                if len(anchors) == 12 and all(len(s) <= 4 for s in secants(w).values()):
                    break
            assert (0, 1, 0) in test(w, anchors, counts)
            counts['configurations with 12 distinct explicit anchors'] += 1
    assert counts['generated-rich lines with 3 total points'] >= 40
    assert counts['generated-rich lines with 4 total points'] >= 40
    assert counts['secants with 3 anchors'] and counts['secants with 4 anchors']
    print(json.dumps(dict(counts), indent=2, sort_keys=True))


if __name__ == '__main__':
    replay()
