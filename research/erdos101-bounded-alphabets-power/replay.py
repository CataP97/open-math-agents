"""Enumerate affine row relations and their supports using exact rationals."""
from fractions import Fraction
from itertools import combinations, product
from collections import defaultdict
from math import comb, gcd
from random import Random
import json


def shapes(alphabet):
    return {tuple(Fraction(x - q[0], q[-1] - q[0]) for x in q)
            for q in combinations(alphabet, 4)}


def relation(alphabet, shape):
    accepted = set(alphabet)
    rows = []
    for start, end in product(alphabet, repeat=2):
        row = tuple(start + (end - start) * t for t in shape)
        if all(x in accepted for x in row):
            rows.append(tuple(int(x) for x in row))
    return rows


def line_key(x, y):
    direction = [b - a for a, b in zip(x, y)]
    factor = gcd(*direction)
    pivot = next(j for j, n in enumerate(direction) if n)
    if direction[pivot] < 0:
        factor = -factor
    direction = tuple(n // factor for n in direction)
    intercept = tuple(direction[pivot] * a - c * x[pivot] for a, c in zip(x, direction))
    return direction, intercept


def affine_on(ordered, pivot):
    lo, hi = ordered[0], ordered[-1]
    width = hi[pivot] - lo[pivot]
    assert width > 0
    return all((row[j] - lo[j]) * width == (hi[j] - lo[j]) * (row[pivot] - lo[pivot])
               for row in ordered for j in range(len(lo)))


def first_variable_quadruple(quad):
    for j in range(len(quad[0])):
        values = {x[j] for x in quad}
        if len(values) == 1:
            continue
        return len(values) == 4 and affine_on(sorted(quad, key=lambda x: x[j]), j)
    return False


def geometry():
    rng = Random(396101)
    sets = [set(product(range(b), repeat=2)) for b in (4, 5, 6)]
    for dimension in (1, 2, 3, 4, 5):
        for _ in range(10):
            origin = [rng.randint(-5, 5) for _ in range(dimension)]
            slope = [rng.randint(-3, 3) for _ in range(dimension)]
            if not any(slope):
                slope[-1] = 1
            known_line = {tuple(a + t * b for a, b in zip(origin, slope)) for t in range(4)}
            alphabets = [set(p[j] for p in known_line) | {rng.randint(-12, 12)}
                         for j in range(dimension)]
            product_words = sorted(product(*alphabets))
            sets.append(known_line | set(rng.sample(product_words, min(len(product_words), 18))))
    lines = tuples = candidates = crossing_candidates = 0
    for points in sets:
        groups = defaultdict(set)
        for x, y in combinations(sorted(points), 2):
            groups[line_key(x, y)].update((x, y))
        exact = sum(comb(len(marked), 4) for marked in groups.values() if len(marked) >= 4)
        lines += sum(len(marked) >= 4 for marked in groups.values())
        tuples += exact
        candidates += comb(len(points), 4)
        assert sum(first_variable_quadruple(q) for q in combinations(sorted(points), 4)) == exact

        fibers = defaultdict(list)
        for x in sorted(points):
            fibers[x[0]].append(x)
        within = sum(first_variable_quadruple(q) for fiber in fibers.values()
                     for q in combinations(fiber, 4))
        crossing = 0
        for shape in combinations(sorted(fibers), 4):
            for q in product(*(fibers[a] for a in shape)):
                crossing_candidates += 1
                crossing += affine_on(q, 0)
        assert within + crossing == exact
    return {"point_sets": len(sets), "quadruples_checked": candidates,
            "crossing_tuples_checked": crossing_candidates,
            "four_rich_lines": lines, "oriented_affine_tuples": tuples}


def replay():
    rnd = Random(101)
    alphabets = {tuple(range(size)) for size in range(4, 8)}
    for size in (4, 5, 6):
        for _ in range(18):
            alphabets.add(tuple(sorted(rnd.sample(range(-12, 19), size))))

    support_cases = profile_cases = max_rows = 0
    pairs = tuple(combinations(range(4), 2))
    for alphabet in sorted(alphabets):
        for t in sorted(shapes(alphabet)):
            rows = relation(alphabet, t)
            max_rows = max(max_rows, len(rows))
            assert all(len({(r[i], r[j]) for r in rows}) == len(rows) for i, j in pairs)
            assert all(sum(a != b for a, b in zip(x, y)) >= 3 for x, y in combinations(rows, 2))
            profile_cases += 1
            for size in range(2, len(rows) + 1):
                for support in combinations(rows, size):
                    projections = [len({r[i] for r in support}) for i in range(4)]
                    assert any(projections[i] * projections[j] > size
                               for i, j in ((0, 3), (0, 1), (1, 3)))
                    support_cases += 1

    return {"alphabets": len(alphabets), "affine_relations": profile_cases,
            "supports": support_cases, "largest_relation": max_rows,
            "geometry": geometry()}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
