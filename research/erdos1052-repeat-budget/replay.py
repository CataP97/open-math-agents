#!/usr/bin/env python3
"""Check the sharp integer endpoints in the product budget."""

from fractions import Fraction
import json


def main():
    seed = 1 + Fraction(5, 65537)
    bound = Fraction(5001, 5000)
    result = {}
    for count, last in ((1, 40421), (2, 80844), (3, 121268)):
        below = seed * (1 + Fraction(5, last))**count - bound
        above = seed * (1 + Fraction(5, last + 1))**count - bound
        assert below > 0 >= above
        result[str(count)] = {
            "lastExcluded": last,
            "firstPermittedByThisInequality": last + 1,
            "excessAtLastExcluded": str(below),
            "excessAtFirstPermitted": str(above),
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
