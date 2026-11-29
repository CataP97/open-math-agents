#!/usr/bin/env python3
"""Verify colour deficits and thresholds on exact finite plane configurations."""

from collections import defaultdict
from itertools import combinations
import json
from math import gcd
from random import Random


def line_key(a, b):
    dx = b[0]-a[0]
    dy = b[1]-a[1]
    constant = dy*a[0]-dx*a[1]
    factor = gcd(abs(dx), gcd(abs(dy), abs(constant)))
    coeffs = (dy//factor, -dx//factor, -constant//factor)
    first = next(x for x in coeffs if x)
    return coeffs if first > 0 else tuple(-x for x in coeffs)


def line_masks(grid):
    points = defaultdict(int)
    for i,j in combinations(range(len(grid)),2):
        points[line_key(grid[i],grid[j])] |= (1<<i) | (1<<j)
    assert all(mask.bit_count() <= 4 for mask in points.values())
    return [mask for mask in points.values() if mask.bit_count()==4]


def check(red, blue, lines):
    assert red & blue == 0
    a,b = red.bit_count(), blue.bit_count()
    total = a+b
    selected = [line for line in lines if (red|blue)&line == line]
    low_blue = [line for line in selected if (line&blue).bit_count() <= 2]
    good = len(low_blue)
    threered = use_red = use_mixed = 0
    for line in low_blue:
        r = (line&red).bit_count()
        q = (line&blue).bit_count()
        assert r+q==4 and q<=2
        use_red += r*(r-1)
        use_mixed += r*q
        threered += r==3
    red_budget = a*(a-1)
    mixed_budget = a*b
    deficit_red = red_budget-use_red
    deficit_mixed = mixed_budget-use_mixed
    assert min(deficit_red,deficit_mixed)>=0
    rhs = 2*red_budget+5*mixed_budget
    assert 24*good+3*threered+2*deficit_red+5*deficit_mixed==rhs
    assert 2*good <= red_budget and 24*good <= rhs
    if good:
        assert a>=2 and 1+8*good <= (2*a-1)**2
        assert (5*total-2-6*a)**2 <= (5*total-2)**2-288*good
    if total:
        assert 2*good <= a*a
        assert (5*total-6*a)**2 <= 25*total*total-288*good
    return len(selected),good,24*good==rhs and good>0


def main():
    grid = [(x,y) for x in range(4) for y in range(4)]
    lines = line_masks(grid)
    universe = (1<<len(grid))-1
    colouring = 0
    four_lines = 0
    useful_lines = 0
    sharp = 0

    def record(red, blue):
        nonlocal colouring, four_lines, useful_lines, sharp
        count, good, equality = check(red,blue,lines)
        colouring+=1
        four_lines+=count
        useful_lines+=good
        sharp+=equality

    for r in range(universe+1):
        record(r, universe^r)
    rng = Random(101)
    for _ in range(4096):
        red = blue = 0
        for i in range(len(grid)):
            colour = rng.randrange(3)
            red |= (colour==1) << i
            blue |= (colour==2) << i
        record(red,blue)
    q = lines[0]
    bits = [1<<i for i in range(len(grid)) if q & (1<<i)]
    one_line_red = bits[0]|bits[1]
    assert check(one_line_red,q^one_line_red,lines)==(1,1,True)
    print(json.dumps({"fullGridColourings": universe+1, "sampledSubsets": 4096, "cases": colouring,
                      "fourLineOccurrences": four_lines, "lowBlueOccurrences": useful_lines,
                      "equalityCases": sharp, "sharpFourPointExample": True}, indent=2))


if __name__ == "__main__":
    main()
