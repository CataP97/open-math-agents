"""Verify the integer evaluation projection and the planar four-point cube counts."""
from collections import defaultdict
from itertools import combinations, product
import json
from math import gcd
from random import Random


def base_for(d, difference_bound):
    return 2*((2*d+1)*(2*d*difference_bound**2)) + difference_bound + 1


def image(point, radix):
    powers = [radix**i for i in range(len(point))]
    return (sum(c*p for c,p in zip(point, powers)),
            sum(i*c*p for i,(c,p) in enumerate(zip(point, powers))))


def det2(x, y, z):
    return (y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0])


def rank_two(x, y, z):
    a = [j-i for i,j in zip(x,y)]
    b = [j-i for i,j in zip(x,z)]
    return any(a[i]*b[j] != a[j]*b[i] for i,j in combinations(range(len(a)),2))


def check_triples():
    rng = Random(101)
    checked = 0
    for dimension in range(2, 7):
        point_set = set()
        while len(point_set) < 48:
            point_set.add(tuple(rng.randint(-4,4) for _ in range(dimension)))
        points = sorted(point_set)
        base = base_for(dimension-1, 8)
        plane = list(map(lambda x: image(x, base), points))
        assert len(set(x[0] for x in plane)) == len(points)
        for i,j,k in combinations(range(len(points)),3):
            assert rank_two(points[i],points[j],points[k]) == (det2(plane[i],plane[j],plane[k]) != 0)
            checked += 1
    return checked


def line(p,q):
    a,b,c = p[1]-q[1], q[0]-p[0], p[0]*q[1]-q[0]*p[1]
    d = gcd(gcd(a,b),c)
    if a<0 or (a==0 and b<0):
        d = -d
    return a//d,b//d,c//d


def cube(d):
    points = list(product(range(4),repeat=d))
    plane = [image(p,base_for(d-1,3)) for p in points]
    by_line = defaultdict(set)
    for i,j in combinations(range(len(points)),2):
        by_line[line(plane[i],plane[j])].update((i,j))
    sizes = [len(points_on_line) for points_on_line in by_line.values()]
    assert max(sizes) == 4
    expected = (6**d-4**d)//2
    assert sizes.count(4) == expected
    return {"dimension": d, "points": len(points), "four_point_lines": expected,
            "line_candidates": len(sizes)}


print(json.dumps({"signed_grid_triples":check_triples(),
                  "whole_cubes":[cube(d) for d in range(1,5)]},indent=2))
