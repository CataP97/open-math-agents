#!/usr/bin/env python3
"""Count exact lines and direction budgets on pairs of integral ellipses."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from math import gcd, isqrt
from random import Random

FORMS = ((1, 0, 1), (1, 1, 2), (2, -1, 3), (3, 2, 4), (2, 3, 2), (4, -4, 5))


def value(form, pt):
    a, b, c = form
    x, y = pt
    return a*x*x + b*x*y + c*y*y


def delta(form):
    a, b, c = form
    return 4*a*c - b*b


def line(p, q):
    dx, dy = q[0]-p[0], q[1]-p[1]
    g = gcd(dx, dy)
    dx, dy = dx//g, dy//g
    if (dx, dy) < (0, 0):
        dx, dy = -dx, -dy
    return dx, dy, p[0]*dy-p[1]*dx


def tau(n):
    return sum(1 + (d*d != n) for d in range(1, isqrt(n)+1) if n % d == 0)


@lru_cache
def direction_budget(form, gap):
    a, b, _ = form
    bound = 4*a*gap
    x_max, y_max = isqrt(bound), isqrt(bound//delta(form))
    directions = {}
    for encoded, y in product(range(-x_max, x_max+1), range(-y_max, y_max+1)):
        x, residue = divmod(encoded-b*y, 2*a)
        if residue or gcd(x, y) != 1:
            continue
        q = value(form, (x, y))
        if 0 < q <= gap and gap % q == 0:
            directions[x,y] = q
    return directions, 2 * sum(tau(gap//q) for q in directions.values())


def audit(form, lo, hi, points, totals):
    assert lo < hi and all(value(form, p) in (lo, hi) for p in points)
    measured = defaultdict(set)
    for p, q in combinations(points, 2):
        measured[line(p, q)].update((p, q))
    directions, bound = direction_budget(form, hi-lo)
    used = {}
    count = 0
    for (dx, dy, offset), marks in measured.items():
        assert len(marks) <= 4
        if len(marks) != 4:
            continue
        count += 1
        a, b, c, d = sorted(marks, key=lambda p: p[0]*dx + p[1]*dy)
        assert [value(form, p) for p in (a,b,c,d)] == [hi,lo,lo,hi]
        assert (a[0]+d[0], a[1]+d[1]) == (b[0]+c[0], b[1]+c[1])

        def steps(x, y):
            gap_x, gap_y = y[0]-x[0], y[1]-x[1]
            num, denom = (gap_x,dx) if dx else (gap_y,dy)
            t, remainder = divmod(num, denom)
            assert t > 0 and remainder == 0 and (t*dx,t*dy) == (gap_x,gap_y)
            return t

        first, middle, last = steps(a,b), steps(b,c), steps(c,d)
        q = directions[dx,dy]
        assert first == last and hi-lo == q*first*(first+middle)
        assert delta(form)*offset**2 == 4*q*hi - q*q*(2*first+middle)**2
        tag = dx, dy, first, offset >= 0
        assert tag not in used
        used[tag] = offset
    assert count <= bound
    totals.update(configurations=1, determinedLines=len(measured), fourPointLines=count)
    if form[1]:
        totals.update(nonzeroCrossTermLines=count)


def main():
    totals = Counter()
    rng = Random(101)
    for form in FORMS:
        levels = defaultdict(set)
        for x,y in product(range(-8,9), repeat=2):
            levels[value(form, (x,y))].add((x,y))
        used = sorted(levels)[:22]
        for lo,hi in combinations(used, 2):
            audit(form, lo, hi, levels[lo]|levels[hi], totals)
        for _ in range(35):
            lo,hi = sorted(rng.sample(used, 2))
            points = sorted(levels[lo]|levels[hi])
            audit(form, lo, hi, rng.sample(points, rng.randrange(len(points)+1)), totals)

        a,b,c = form
        for dx,dy in ((1,0),(0,1),(1,1),(2,1),(2,-1)):
            zx,zy = b*dx+2*c*dy, -(2*a*dx+b*dy)
            for h in range(2,5):
                lo,hi = value(form, (zx+dx,zy+dy)), value(form, (zx+h*dx,zy+h*dy))
                points = {(sign*zx+t*dx, sign*zy+t*dy)
                          for sign in (-1,1) for t in (-h,-1,1,h)}
                audit(form, lo, hi, points, totals)

    print(json.dumps(dict(sorted(totals.items())), indent=2))


if __name__ == "__main__":
    main()
