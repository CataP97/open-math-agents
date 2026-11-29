#!/usr/bin/env python3
"""Compare the allocation test with direct enumeration of bounded exponents."""

import functools
import itertools
import json
import math


def valuation(value, p):
    assert value > 0 and p > 1
    total = 0
    while value % p == 0:
        value //= p
        total += 1
    return total


@functools.cache
def order(q, modulus):
    if math.gcd(q, modulus) != 1:
        return 0
    residue = q % modulus
    exponent = 1
    while residue != 1:
        residue = residue * q % modulus
        exponent += 1
        assert exponent <= modulus
    return exponent


def allocations(k, donors):
    if donors == 0:
        if k == 0:
            yield ()
    elif donors == 1:
        yield (k,)
    else:
        for first in range(k + 1):
            for tail in allocations(k - first, donors - 1):
                yield first, *tail


def allocation_witness(requirements, bases, caps):
    rows = [tuple(allocations(k, len(bases))) for _, k in requirements]
    for matrix in itertools.product(*rows):
        exponents = []
        for j, (q, cap) in enumerate(zip(bases, caps, strict=True)):
            orders = [
                order(q, p ** row[j])
                for (p, _), row in zip(requirements, matrix, strict=True)
                if row[j]
            ]
            if any(o == 0 or o % 2 for o in orders):
                break
            halves = [o // 2 for o in orders]
            if len({valuation(d, 2) for d in halves}) > 1:
                break
            least = math.lcm(*halves)
            if least > cap:
                break
            exponents.append(least)
        else:
            return tuple(exponents)
    return None


def provides(requirements, bases, exponents):
    factors = (1 + q ** e for q, e in zip(bases, exponents, strict=True))
    total = math.prod(factors)
    return all(total % p**k == 0 for p, k in requirements)


def direct_witness(requirements, bases, caps):
    choices = [range(1, cap + 1) for cap in caps]
    return next((e for e in itertools.product(*choices) if provides(requirements, bases, e)), None)


def main():
    prime_pool = (3, 5, 7, 11, 13)
    requirements = [()]
    requirements.extend(((p, k),) for p in prime_pool for k in range(4))
    requirements.extend(
        ((p, k), (r, m)) for p, r in itertools.combinations(prime_pool, 2)
        for k in range(1, 4) for m in range(1, 4)
    )
    requirements.extend(( ((5, 4),), ((3, 1), (5, 1), (7, 1)) ))
    supports = ((), (2,), (3,), (2, 3), (2, 5), (3, 7), (2, 3, 5), (3, 5, 7), (2, 7, 11))
    cap_patterns = ((0, 3, 7), (1, 2, 3), (4, 2, 3), (3, 4, 7),
                    (7, 5, 1), (9, 9, 9), (10, 10, 10), (12, 11, 8))
    bounded_checks = 0
    feasible = 0
    for bases, pattern, needs in itertools.product(supports, cap_patterns, requirements):
        caps = pattern[:len(bases)]
        canonical = allocation_witness(needs, bases, caps)
        direct = direct_witness(needs, bases, caps)
        assert (canonical is None) == (direct is None), (needs, bases, caps, canonical, direct)
        if canonical is not None:
            assert all(1 <= e <= cap for e, cap in zip(canonical, caps, strict=True))
            assert provides(needs, bases, canonical), (needs, bases, canonical)
            feasible += 1
        bounded_checks += 1

    assert allocation_witness(((5, 4),), (2, 3), (9, 9)) is None
    assert allocation_witness(((5, 4),), (2, 3), (10, 10)) == (10, 10)
    assert [valuation(1 + q**10, 5) for q in (2, 3)] == [2, 2]
    assert allocation_witness(((5, 1), (7, 1)), (3,), (12,)) is None

    factors = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 25)
    share_checks = 0
    for terms in itertools.combinations_with_replacement(factors, 3):
        product = math.prod(terms)
        for p in (2, 3, 5, 7):
            capacities = [valuation(t, p) for t in terms if t % p == 0]
            assert sum(capacities) == valuation(product, p)
            for demand in range(1, sum(capacities) + 1):
                donors = len(capacities)
                share = (demand + donors - 1) // donors
                assert share <= max(capacities), (terms, p, demand, share)
                share_checks += 1

    sharpness_checks = 0
    for demand, donors in itertools.product(range(1, 101), range(1, 7)):
        quotient, remainder = divmod(demand, donors)
        balanced = [quotient + (i < remainder) for i in range(donors)]
        assert sum(balanced) == demand
        actual = sum(weight > 0 for weight in balanced)
        assert max(balanced) == (demand + actual - 1) // actual
        sharpness_checks += 1

    print(json.dumps({"boundedSystems": bounded_checks, "feasibleSystems": feasible,
                      "ceilingShares": share_checks, "sharpnessCases": sharpness_checks,
                      "sharpExample": {"p": 5, "k": 4, "bases": [2, 3], "leastCommonCap": 10}},
                     indent=2))


if __name__ == "__main__":
    main()
