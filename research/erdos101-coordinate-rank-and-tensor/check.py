"""Exact finite checks for the bounded-coordinate counting argument."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph_check():
    count = 0
    for n in range(7):
        all_edges = list(combinations(range(n), 2))
        for edges in range(1 << len(all_edges)):
            adjacency = [0] * n
            for i in vertices(edges):
                a, b = all_edges[i]
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
            later_sizes = []
            remaining = (1 << n) - 1
            while remaining:
                v = min(vertices(remaining), key=lambda x: (adjacency[x] & remaining).bit_count())
                later_sizes.append((adjacency[v] & remaining).bit_count())
                remaining ^= 1 << v
            d = max(later_sizes, default=0)
            assert d * (d + 1) <= 2 * edges.bit_count()
            by_size = [0] * (n + 1)
            for clique in range(1 << n):
                if all((adjacency[v] | (1 << v)) & clique == clique for v in vertices(clique)):
                    by_size[clique.bit_count()] += 1
            for q in (2, 3, 4):
                weighted = sum(c * (q - 1)**k for k, c in enumerate(by_size))
                first_vertex_bound = 1 + (q - 1) * sum(q**deg for deg in later_sizes)
                assert weighted <= first_vertex_bound <= q**d * (1 + (q - 1) * n)
            count += 1
    return count


def core_check():
    rng = Random(101)
    checked = 0
    for n in range(4, 13):
        for _ in range(10):
            candidates = list(combinations(range(n), 4))
            rng.shuffle(candidates)
            used = set()
            edges = []
            for e in candidates:
                pairs = set(combinations(e, 2))
                if pairs.isdisjoint(used) and rng.random() < 0.75:
                    used.update(pairs)
                    edges.append(sum(1 << v for v in e))
            if not edges:
                continue
            count = [sum((edge & subset) == edge for edge in edges)
                     for subset in range(1 << n)]
            for eps in (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)):
                delta = Fraction(len(edges), n*n)
                coeff = (1 - eps) * delta
                subset = max(range(1 << n),
                             key=lambda s: count[s] - coeff * s.bit_count()**2)
                s = subset.bit_count()
                assert count[subset] - coeff * s*s >= eps * len(edges)
                assert 6 * count[subset] <= comb(s, 2)
                assert s*s >= 12 * eps * len(edges)
                for v in vertices(subset):
                    assert count[subset] - count[subset ^ (1 << v)] >= coeff * (2*s - 1)
                checked += 1
    return checked


def affine_rectangle_check():
    rng = Random(252487)
    checked = 0
    for q in range(4, 8):
        for alphabet in (tuple(range(q)), tuple(sorted(rng.sample(range(30), q)))):
            directions = {(Fraction(b - a, d - a), Fraction(c - a, d - a))
                          for a, b, c, d in combinations(alphabet, 4)}
            subsets = [tuple(alphabet[i] for i in vertices(mask))
                       for mask in range(1, 1 << q)]
            for t, u in directions:
                # Clearing each denominator preserves the cardinality.
                first_values = {(x, y): (t.denominator - t.numerator)*x + t.numerator*y
                                for x, y in product(alphabet, repeat=2)}
                second_values = {(x, y): (u.denominator - u.numerator)*x + u.numerator*y
                                 for x, y in product(alphabet, repeat=2)}
                for a, b in product(subsets, repeat=2):
                    first = {first_values[pair] for pair in product(a, b)}
                    second = {second_values[pair] for pair in product(a, b)}
                    assert len(first) >= len(a) + len(b) - 1
                    assert len(second) >= len(a) + len(b) - 1
                    assert (len(first) * len(second) == len(a) * len(b)) == (
                        len(a) == len(b) == 1)
                    checked += 1
    return checked


def count_direct(points):
    result = 0
    for a, b, *rest in combinations(sorted(points), 4):
        axis = next(i for i in range(len(a)) if a[i] != b[i])
        if all((x[j] - a[j]) * (b[axis] - a[axis]) == (x[axis] - a[axis]) * (b[j] - a[j])
               for x in rest for j in range(len(a))):
            result += 1
    return result


def count_by_fibers(points):
    if len(points) < 4:
        return 0
    fibers = {}
    for x, *tail in points:
        fibers.setdefault(x, set()).add(tuple(tail))
    count = sum(count_by_fibers(fiber) for fiber in fibers.values())
    for a, b, c, d in combinations(sorted(fibers), 4):
        for x, y in product(fibers[a], fibers[d]):
            # Cross-multiply to keep affine membership exact.
            first = tuple(Fraction((d - b) * i + (b - a) * j, d - a) for i, j in zip(x, y))
            second = tuple(Fraction((d - c) * i + (c - a) * j, d - a) for i, j in zip(x, y))
            count += first in fibers[b] and second in fibers[c]
    return count


def tensor_count_check():
    rng = Random(101 + 252487)
    cases = [set(product(range(4), repeat=2)), set(product((0, 1, 4, 9), repeat=2))]
    for alphabet in (range(4), (0, 1, 4, 9), range(5)):
        grid = list(product(alphabet, repeat=3))
        cases.extend(set(rng.sample(grid, 18)) for _ in range(8))
    for points in cases:
        assert count_direct(points) == count_by_fibers(points)
    assert count_direct(cases[0]) > 0
    return len(cases)


def threshold_check():
    for q in range(4, 101):
        initial = Fraction(1, 100 * q**9)
        assert 2*q*initial <= Fraction(2, 5*q*q)**4
        rounds = 1 + (q - 1).bit_length()
        assert 2**(rounds - 1) + 1 > q and 2**rounds <= 4*q
        threshold = initial
        for _ in range(rounds):
            threshold = threshold**2 / 4
        assert threshold == 4 * (initial / 4)**(2**rounds)
        assert threshold**2 / 32 >= Fraction(1, 2 * (400 * q**9)**(8*q))
    return 97


if __name__ == "__main__":
    print("Graphs with three exact weight checks apiece:", graph_check())
    print("Quadratic cores for seeded linear four-uniform systems:", core_check())
    print("Affine endpoint support pairs:", affine_rectangle_check())
    print("Direct and recursive counts of collinear quadruples:", tensor_count_check())
    print("Quantitative gap thresholds:", threshold_check())
