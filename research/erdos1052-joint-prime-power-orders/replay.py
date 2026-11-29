#!/usr/bin/env python3
"""Check the joint exponent criterion against direct modular powers."""

from itertools import combinations
import json
from math import gcd, lcm

TARGETS = ((3, 1), (3, 2), (5, 1), (5, 2), (7, 1), (7, 2), (11, 1), (13, 2))
MAX_EXPONENT = 96


def multiplicative_order(base, modulus):
    if gcd(base, modulus) != 1:
        return 0
    current = base % modulus
    for exponent in range(1, modulus):
        if current == 1:
            return exponent
        current = current * base % modulus
    raise AssertionError((base, modulus))


def criterion(orders):
    orders = tuple(orders)
    if any(order == 0 or order % 2 for order in orders):
        return None
    halves = [order // 2 for order in orders]
    if len({half & -half for half in halves}) != 1:
        return None
    return lcm(*halves)


def valuation(value, prime):
    count = 0
    while value % prime == 0:
        value //= prime
        count += 1
    return count


def check_lifted_orders():
    checks = 0
    for base in range(39):
        for prime in sorted({p for p, _ in TARGETS}):
            order = multiplicative_order(base, prime)
            if order == 0 or order % 2:
                continue
            half = order // 2
            height = valuation(1 + base**half, prime)
            assert height >= 1
            for power in range(1, 6):
                modulus = prime**power
                minimum = half * prime**max(0, power - height)
                exponents = (*range(97), minimum, 2 * minimum, 3 * minimum)
                for exponent in exponents:
                    seen = pow(base, exponent, modulus) == modulus - 1
                    assert seen == (exponent % (2 * minimum) == minimum)
                    checks += 1
    return checks


def main():
    moduli = tuple(prime**power for prime, power in TARGETS)
    subsets = tuple(group for size in range(1, 5)
                    for group in combinations(range(len(moduli)), size))
    counts = {"families": 0, "compatibleFamilies": 0, "incompatibleFamilies": 0,
              "smallExponentChecks": 0, "largeExponentChecks": 0}
    for base in range(39):
        orders = tuple(multiplicative_order(base, modulus) for modulus in moduli)
        direct = tuple(tuple(pow(base, exponent, modulus) == modulus - 1
                             for exponent in range(MAX_EXPONENT + 1))
                       for modulus in moduli)
        for group in subsets:
            minimum = criterion(orders[i] for i in group)
            counts["families"] += 1
            counts["compatibleFamilies" if minimum is not None else "incompatibleFamilies"] += 1
            for exponent in range(MAX_EXPONENT + 1):
                expect = minimum is not None and exponent % (2 * minimum) == minimum
                seen = all(direct[i][exponent] for i in group)
                assert expect == seen, (base, group, exponent, minimum)
                counts["smallExponentChecks"] += 1
            if minimum is not None:
                for multiplier in (1, 2, 3, 4):
                    exponent = minimum * multiplier
                    seen = all(pow(base, exponent, moduli[i]) == moduli[i] - 1 for i in group)
                    assert seen == bool(multiplier % 2), (base, group, exponent)
                    counts["largeExponentChecks"] += 1

    power_example = tuple(multiplicative_order(2, modulus) for modulus in (25, 169))
    conflict_example = tuple(multiplicative_order(3, modulus) for modulus in (5, 7))
    assert power_example == (20, 156) and criterion(power_example) == 390
    assert conflict_example == (4, 6) and criterion(conflict_example) is None
    counts["liftedOrderChecks"] = check_lifted_orders()
    counts["examples"] = {
        "twoToTwentyFiveAndOneHundredSixtyNine": {"orders": power_example, "leastExponent": 390},
        "threeToFiveAndSeven": {"orders": conflict_example, "leastExponent": None},
    }
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
