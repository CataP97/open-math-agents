"""Check primal line counts against the two finite dual constraints."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from random import Random


def primal_lines(points):
    out = defaultdict(set)
    for p,q in combinations(points,2):
        a,b = q[1]-p[1], p[0]-q[0]
        c = a*p[0]+b*p[1]
        d = gcd(a,b)
        if a < 0 or (a == 0 and b < 0):
            d = -d
        out[a//d,b//d,c//d].update((p,q))
    return out


def dual_vertices(points):
    out = defaultdict(set)
    for p,q in combinations(points,2):
        if p[0] == q[0]:
            continue
        x = Fraction(q[1]-p[1],q[0]-p[0])
        y = p[0]*x-p[1]
        out[x,y].update((p,q))
    return out


def verify(points):
    primal = primal_lines(points)
    dual = dual_vertices(points)
    parallel_cap = max(Counter(p[0] for p in points).values(),default=0) <= 4
    finite_cap = max(map(len,dual.values()),default=0) <= 4
    no_five = max(map(len,primal.values()),default=0) <= 4
    assert no_five == (parallel_cap and finite_cap)
    four = {key:value for key,value in primal.items() if len(value) == 4}
    dual_four = {key:value for key,value in dual.items() if len(value) == 4}
    nonvertical = [(a,b,c) for (a,b,c) in four if b != 0]
    q_of_line = lambda a,b,c: (Fraction(-a,b),Fraction(-c,b))
    assert {q_of_line(*key) for key in nonvertical} == set(dual_four)
    for key in nonvertical:
        assert four[key] == dual_four[q_of_line(*key)]
    assert len(four)-len(dual_four) <= len(points)
    for (x,y), sources in dual.items():
        assert sources == {p for p in points if y == p[0]*x-p[1]}
    return len(primal),len(dual),len(four)


def main():
    rng = Random(101)
    grid = list(product(range(-4,6),repeat=2))
    cases = [
        [],
        [(0,0)],
        [(0,j) for j in range(5)],
        [(j,0) for j in range(5)],
        list(product(range(4),repeat=2)),
        list(product(range(4),range(6))),
        [(j,j*j) for j in range(12)],
    ]
    cases.extend(rng.sample(grid,rng.randrange(2,28)) for _ in range(960))
    lines = vertices = fours = 0
    for points in cases:
        n,m,k = verify(points)
        lines += n
        vertices += m
        fours += k
    print(f"{len(cases)} point sets, {lines} primal lines, {vertices} dual vertices, "
          f"{fours} four-point lines")


if __name__ == "__main__":
    main()
