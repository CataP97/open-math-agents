#!/usr/bin/env python3
"""Check the exact simple-prime candidates left by the abundance interval."""

from fractions import Fraction
import json
from math import isqrt

CAP = Fraction(1073818813, 1073741824)
DELTA = Fraction(1, 625000000)
UNUSED = {223, 607, 7933}


def factors(n):
    result = set()
    for d in range(2, isqrt(n) + 1):
        if n % d:
            continue
        result.add(d)
        while n % d == 0:
            n //= d
        if d*d > n:
            break
    if n > 1:
        result.add(n)
    return result


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def ceil(n):
    return -((-n.numerator) // n.denominator)


def floor(n):
    return n.numerator // n.denominator


def interval(first, lower, upper):
    term = 1 + Fraction(1, first)
    assert term < lower <= upper
    return ceil(term / (upper - term)), floor(term / (lower - term))


def main():
    lower = CAP*(1-DELTA)/(1 + Fraction(1, 2**23))
    assert (1+Fraction(1, 28000))**2 < lower
    smaller = [p for p in range(13947, 28001) if prime(p) and factors(p+1) <= {2} | UNUSED]
    assert smaller == [19423]
    lo, hi = interval(19423, lower, CAP)
    allowed = {2, 19423} | UNUSED
    assert (lo, hi) == (49468, 49765)
    assert not [q for q in range(lo, hi+1) if prime(q) and factors(q+1) <= allowed]
    rows = {}
    for depth in range(16, 23):
        upper = CAP/(1+Fraction(1, 2**depth))
        lower = upper*(1-DELTA)
        low_prime_cap = 35500
        assert (1+Fraction(1, low_prime_cap))**2 < lower
        possible = [p for p in range(13947, low_prime_cap+1) if prime(p) and factors(p+1) <= {2} | UNUSED]
        assert possible == [19423]
        q_lo, q_hi = interval(19423, lower, upper)
        survivors = [q for q in range(q_lo, q_hi+1) if prime(q)
                     and q % 3 != 2 and q % 5 != 4
                     and all(r in allowed or r >= 25000 for r in factors(q+1))]
        rows[depth] = {"lower": q_lo, "upper": q_hi, "survivors": survivors}
    print(json.dumps({"uniformDepth23": {"first": 19423, "secondRange": [lo, hi]},
                      "smallerFixedDepths": rows}, indent=2))


if __name__ == "__main__":
    main()
