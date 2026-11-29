#!/usr/bin/env python3
"""Verify the curved-strip outlier bound using exact rational coordinates."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from random import Random
import json


def baseline(x, k, quartic):
    return k * x*x + quartic * x**4


def line(p, q):
    if p[0] == q[0]:
        return "vertical", p[0]
    m = (q[1] - p[1]) / (q[0] - p[0])
    return m, p[1] - m * p[0]


def audit(core, outside, k, quartic, lower, width, totals):
    assert core.isdisjoint(outside)
    assert all(lower <= y - baseline(x, k, quartic) <= lower + width for x, y in core)
    P = core | outside
    lines = defaultdict(set)
    for p, q in combinations(P, 2):
        lines[line(p, q)].update((p, q))

    near = sum(p[0] != q[0] and k * (p[0] - q[0])**2 <= width
               for p, q in combinations(core, 2))
    retained_graphs = retained_verticals = exceptional = 0
    for (slope, _), marks in lines.items():
        if len(marks) != 4:
            continue
        kept = marks & core
        if len(kept) < 3:
            assert len(marks & outside) >= 2
            exceptional += 1
        elif slope == "vertical":
            retained_verticals += 1
        else:
            xs = sorted(x for x, y in kept)
            assert k * min(b - a for a, b in zip(xs, xs[1:]))**2 <= width
            retained_graphs += 1
    assert retained_graphs <= near
    assert 3 * retained_verticals <= len(core)
    assert exceptional <= comb(len(outside), 2)
    assert sum(len(M) == 4 for M in lines.values()) == retained_graphs + retained_verticals + exceptional
    totals.update(configurations=1, determinedLines=len(lines), retainedGraphLines=retained_graphs,
                  retainedVerticalLines=retained_verticals, exceptionalLines=exceptional)


def main():
    totals = Counter()
    core = [(Q(x), Q(x*x + h)) for x in (-1, 0, 1) for h in (0, 1, 2)]
    extras = [(Q(-2), Q(-2)), (Q(2), Q(2)), (Q(0), Q(-1))]
    for mask in range(1 << (len(core) + len(extras))):
        C = {point for i, point in enumerate(core) if mask & (1 << i)}
        E = {point for j, point in enumerate(extras, len(core)) if mask & (1 << j)}
        audit(C, E, Q(1), Q(0), Q(0), Q(2), totals)

    rng = Random(101)
    for _ in range(400):
        k, quartic, width = Q(rng.randrange(1, 8), 3), Q(rng.randrange(5), 10), Q(rng.randrange(12), 4)
        candidates = {(Q(x, 3), baseline(Q(x, 3), k, quartic) + width * Q(h, 3))
                      for x in range(-5, 8) for h in range(4)}
        C = set(rng.sample(sorted(candidates), rng.randrange(12)))
        outsiders = {(Q(rng.randrange(-9, 10), 3), Q(rng.randrange(-12, 18), 2))
                     for _ in range(rng.randrange(12))}
        audit(C, outsiders - C, k, quartic, Q(0), width, totals)

    for curvature in (Q(1, 4), Q(1), Q(4, 3)):
        for step in range(1, 31):
            h = Q(step, 11)
            marks = [(i*h, 2 * curvature * h * i*h) for i in range(4)]
            C, E = set(marks[:3]), {marks[3]}
            D = curvature * h*h
            assert {y - curvature * x*x for x, y in C} == {Q(0), D}
            assert next(y - curvature*x*x for x, y in E) < 0
            assert all(curvature * (p[0] - q[0])**2 >= D for p, q in combinations(C, 2))
            audit(C, E, curvature, Q(0), Q(0), D, totals)

    print(json.dumps(dict(sorted(totals.items())), indent=2))


if __name__ == "__main__":
    main()
