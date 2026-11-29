#!/usr/bin/env python3
"""Replay the affine comparison identity and entropy bounds on finite row laws."""

from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
import json
import random


def sign(x):
    return (x > 0) - (x < 0)


def real(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def entropy(weights):
    return -sum((real(w) * real(w).ln() for w in weights if w), Decimal(0))


def check_identity():
    seen = 0
    ties = 0
    for times in combinations(range(-3, 4), 3):
        for slope, intercept in product(range(-6, 7), repeat=2):
            row = [slope * t + intercept for t in times]
            s, t, u = map(sign, row)
            assert s * t + t * u - s * u == int(slope != 0 or intercept != 0)
            seen += 1
            ties += row.count(0) == 1
    return seen, ties


def marginals(rows, weights, indices):
    result = Counter()
    for row, weight in zip(rows, weights):
        result[tuple(row[i] for i in indices)] += weight
    return result


def comparison(rows, weights, i, j):
    return sum(weights[a] * weights[b] * sign(x[i] - y[i]) * sign(x[j] - y[j])
               for a, x in enumerate(rows) for b, y in enumerate(rows))


def check_law(rows, weights, times, epsilon, counts):
    sorted_indices = sorted(range(4), key=times.__getitem__)
    i, j, k = sorted_indices[:3]
    noncollision = 1 - sum(weight**2 for weight in weights)
    correlated = comparison(rows, weights, i, j) + comparison(rows, weights, j, k)
    assert correlated - comparison(rows, weights, i, k) == noncollision

    individual = [marginals(rows, weights, (j,)) for j in range(4)]
    marginal_entropy = [entropy(m.values()) for m in individual]
    row_entropy = entropy(weights)
    gain = sum(marginal_entropy) - 2 * row_entropy
    alphabet = len({value for row in rows for value in row})
    maximum_rows = max(1, alphabet**2)
    scale = Decimal(1) + Decimal(maximum_rows).ln()
    assert gain + epsilon >= row_entropy / (10000 * scale)

    atom = max(range(len(rows)), key=weights.__getitem__)
    off_atom = 1 - weights[atom]
    assert gain + epsilon >= real(off_atom)**2 / 144
    if not off_atom:
        counts["pointMassLaws"] += 1
    elif off_atom < Fraction(1, 8):
        counts["nearAtomLaws"] += 1
        assert gain + epsilon >= real(off_atom) / 6 - real(off_atom)**2
        assert gain + epsilon >= real(off_atom) / 24
        events = [
            sum(weight for row, weight in zip(rows, weights)
                if row[a] != rows[atom][a] and row[b] != rows[atom][b])
            for a, b in ((0, 1), (1, 2), (0, 2))
        ]
        assert sum(events) >= off_atom
    else:
        counts["spreadLaws"] += 1
        assert gain + epsilon >= Decimal(1) / 9216

    for i, j in combinations(range(4), 2):
        joint = marginals(rows, weights, (i, j))
        independent = {(a[0], b[0]): wa * wb
                       for a, wa in individual[i].items()
                       for b, wb in individual[j].items()}
        divergence = sum((real(w) * (real(w) / real(independent[ab])).ln()
                          for ab, w in joint.items() if w), Decimal(0))
        l1 = sum(abs(independent.get(cell, 0) - joint.get(cell, 0))
                 for cell in set(independent) | set(joint))
        gap = marginal_entropy[i] + marginal_entropy[j] - row_entropy
        assert abs(gap - divergence) <= epsilon
        assert real(l1)**2 <= 4 * divergence + epsilon
        assert real(comparison(rows, weights, i, j))**2 <= 16 * gap + epsilon
        counts["pairComparisons"] += 1


def main():
    samples, ties = check_identity()
    rng = random.Random(101)
    coefficients = list(product(range(-4, 5), repeat=2))
    counts = dict(signIdentities=samples, oneTieIdentities=ties, pointMassLaws=0,
                  nearAtomLaws=0, spreadLaws=0, pairComparisons=0)
    with localcontext() as context:
        context.prec = 70
        epsilon = Decimal(10)**-57
        for case in range(192):
            times = rng.sample(range(-7, 8), 4)
            size = rng.randrange(2, 10)
            rows = [tuple(a*t+b for t in times) for a, b in rng.sample(coefficients, size)]
            if case % 8 == 0:
                weights = [Fraction(1)] + [Fraction(0)] * (size - 1)
            elif case % 3 == 0:
                if case % 2 == 0:
                    tail = Fraction(rng.randrange(1, 9), 80)
                else:
                    tail = Fraction(1, 2**rng.randrange(7, 90))
                weights = [1-tail] + [tail/(size-1)]*(size-1)
            else:
                raw = [rng.randrange(1, 60) for _ in rows]
                weights = [Fraction(w, sum(raw)) for w in raw]
            check_law(rows, weights, times, epsilon, counts)
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
