#!/usr/bin/env python3
"""Independently enumerate rich lines and their incidence degrees on quadratic levels."""

from collections import Counter, defaultdict
from itertools import combinations
import json
from math import gcd


def line(a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    divisor = gcd(dx, dy)
    nx, ny = dy // divisor, -dx // divisor
    if (nx, ny) < (0, 0):
        nx, ny = -nx, -ny
    return nx, ny, nx*a[0] + ny*a[1]


def direct_rich_lines(points):
    supports = defaultdict(set)
    for a, b in combinations(sorted(points), 2):
        supports[line(a, b)].update((a, b))
    return [marks for marks in supports.values() if len(marks) == 4]


def main():
    forms = ((1,0,-2),(1,1,-1),(1,3,1),(2,1,-1),(1,1,1),(1,0,2),
             (2,3,1),(0,1,0),(3,0,-5),(1,-2,-1),(3,1,3),(1,4,2))
    gaps = (2,3,5,7,11,13,17,19)
    result = []
    for a, b, c in forms:
        assert 4*a*c-b*b
        configuration_count = line_count = max_degree = 0
        most_incident = None
        levels = defaultdict(set)
        for x in range(-36,37):
            for y in range(-36,37):
                z = a*x*x+b*x*y+c*y*y
                if z and -100 <= z <= 100:
                    levels[z].add((x,y))
        for lo in range(-100,101):
            for gap in gaps:
                hi = lo+gap
                if lo == 0 or hi == 0 or hi > 100:
                    continue
                points = levels[lo] | levels[hi]
                if len(points) < 4:
                    continue
                rich = direct_rich_lines(points)
                degrees = Counter(p for marks in rich for p in marks)
                for p, degree in degrees.items():
                    if degree > max_degree:
                        max_degree = degree
                        most_incident = {"levels": [lo, hi], "point": p, "lines": len(rich)}
                assert max(degrees.values(), default=0) <= 4 and len(rich) <= len(points)
                configuration_count += 1
                line_count += len(rich)
        result.append({"form": [a,b,c], "configurations": configuration_count,
                       "richLines": line_count, "highestDegree": max_degree,
                       "highestDegreeExample": most_incident})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
