#!/usr/bin/env python3
"""Count actual lattice lines and check the signed divisor injection."""

from collections import Counter, defaultdict
from itertools import combinations, product
import json
from math import gcd, isqrt
from random import Random


def value(quad, x):
    a, b, c = quad
    return a*x*x + b*x + c


def key(p, q):
    x, y = p
    u, v = q
    a, b = v-y, x-u
    g = gcd(a, b)
    assert g > 0
    a, b = a//g, b//g
    if a < 0 or (a == 0 and b < 0):
        a, b = -a, -b
    return a, b, a*x+b*y


def tau(n):
    if not n:
        return 0
    return sum(1 + (d*d != n) for d in range(1, isqrt(n)+1) if n % d == 0)


def budget(p, q, X):
    total = 0
    for u in X:
        gap = value(q, u)-value(p, u)
        if gap % q[0] == 0:
            total += tau(abs(gap//q[0]))
    return total


def audit(p, q, X, Y, totals):
    P = {(x, value(p, x)): x for x in X}
    Q = {(y, value(q, y)): y for y in Y}
    marks = P.keys() | Q.keys()
    lines = defaultdict(set)
    for a, b in combinations(marks, 2):
        lines[key(a, b)].update((a, b))

    admissible = 0
    codes = {}
    for line, hits in lines.items():
        if len(hits) != 4:
            continue
        admissible += 1
        A = hits & P.keys()
        B = hits & Q.keys()
        assert len(A) == len(B) == 2 and A.isdisjoint(B)
        r, s = (Q[t] for t in B)
        assert r != s
        for a in A:
            u = P[a]
            gap = value(q, u)-value(p, u)
            assert gap == q[0]*(u-r)*(u-s) != 0
            assert (u-r) != 0 and (u-s) != 0
            for d in (u-r, u-s):
                assert (u, d) not in codes
                codes[u,d] = line

    assert len(codes) == 4*admissible
    assert 2*admissible <= min(budget(p, q, X), budget(q, p, Y))
    totals.update(configurations=1, determinedLines=len(lines), fourPointLines=admissible,
                  attributedCodes=len(codes), crossCurveOverlaps=len(P.keys() & Q.keys()))
    if p[0] != q[0]:
        totals.update(unequalCurvatureFourPointLines=admissible)


def main():
    totals = Counter()
    for a, c, e in product((-2, -1, 1, 2), (-1, 0, 1), range(-8, 9)):
        p, q = (1, 0, 0), (a, c, e)
        audit(p, q, range(-5, 6), range(-5, 6), totals)

    rng = Random(101)
    for _ in range(400):
        p = rng.choice((-3, -2, -1, 1, 2, 3)), rng.randrange(-4, 5), rng.randrange(-9, 10)
        q = rng.choice((-3, -2, -1, 1, 2, 3)), rng.randrange(-4, 5), rng.randrange(-9, 10)
        X = rng.sample(range(-12, 13), rng.randrange(4, 19))
        Y = rng.sample(range(-12, 13), rng.randrange(4, 19))
        audit(p, q, X, Y, totals)

    for a, b, c in product((-3, -1, 2, 4), (-1, 0, 1), (-4, -3, 3, 4)):
        # The four chosen marks lie on y=0. The two quadratics can have opposite signs.
        p, q = (a, 0, -a), (b or 1, -(b or 1)*c, 0)
        audit(p, q, (-1, 1), (0, c), totals)

    print(json.dumps(dict(sorted(totals.items())), indent=2))


if __name__ == "__main__":
    main()
