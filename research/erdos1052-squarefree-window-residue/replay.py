#!/usr/bin/env python3
"""Independently replay the shifted-product congruences and prime bounds."""

from itertools import combinations, product
import json
from math import isqrt, prod
from random import Random


def second(xs):
    return sum(x * y for x, y in combinations(xs, 2))


def final_index(k, prefix):
    stride = 1 << (k + 1)
    modulus = 1 << (k + 16)
    goal = 1 + (1 << (k + 15))
    value = prod(1 + stride * x for x in prefix) % modulus
    correction = (goal * pow(value, -1, modulus) - 1) % modulus
    assert correction % stride == 0
    return correction // stride


def check_depth(k, xs):
    assert xs and min(xs) > 0
    stride = 1 << (k + 1)
    modulus = 1 << (k + 16)
    residue = 1 + (1 << (k + 15))
    actual = prod(1 + stride * x for x in xs)
    assert actual % modulus == residue
    total = sum(xs)
    pair = second(xs)
    assert (total + stride * pair) % (1 << 15) == (1 << 14)
    least = 1 << min(k + 1, 14)
    assert total % least == 0
    assert least <= total <= len(xs) * max(xs)
    if k <= 13:
        assert (total // stride + pair) % (1 << (14 - k)) == (1 << (13 - k))
    else:
        assert total % (1 << 15) == (1 << 14)
    assert stride * least <= len(xs) * (max(1 + stride * x for x in xs) - 1)
    half = prod((1 + stride * x + 1) // 2 for x in xs)
    if k >= 8:
        assert (half + (1 << (2 * k)) * pair) % (1 << (k + 15)) == 1 + (1 << (k + 14))
    if k >= 15:
        assert half % (1 << (k + 15)) == 1 + (1 << (k + 14))


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def exact_prime_samples(k):
    stride = 1 << (k + 1)
    pool = [x for x in range(1, 300) if prime(1 + stride * x)]
    for size in (0, 1, 3):
        prefix = pool[:size]
        base = final_index(k, prefix)
        gen = (base + j * (1 << 15) for j in range(1000))
        last = next(x for x in gen if x > 0 and x not in prefix and prime(1 + stride * x))
        yield prefix + [last]


def valuation_two(n):
    return (n & -n).bit_length() - 1


def main():
    expansion_cases = 0
    for stride in range(2, 13):
        for length in range(5):
            for xs in product(range(5), repeat=length):
                raw = prod(1 + stride * x for x in xs)
                truncated = 1 + stride * sum(xs) + stride**2 * second(xs)
                assert raw >= truncated and (raw - truncated) % stride**3 == 0
                expansion_cases += 1

    rng = Random(1052)
    residual_cases = 0
    for k in range(7, 41):
        for _ in range(64):
            prefix = [rng.randrange(1, 2**17) for _ in range(rng.randrange(8))]
            last = final_index(k, prefix) + (1 << 15) * rng.randrange(1, 5)
            check_depth(k, [*prefix, last])
            residual_cases += 1

    prime_cases = 0
    for k in range(7, 16):
        for xs in exact_prime_samples(k):
            check_depth(k, xs)
            prime_cases += 1
    forced = (3, 5, 7, 19, 31, 223, 607, 3967, 7933)
    assert all(prime(p) and p < 25_000 and (p - 1) % (1 << 11) != 0 for p in forced)
    simple_supply = valuation_two(prod(1 + p for p in forced))
    assert simple_supply == 31
    for e in range(1, 129):
        assert valuation_two(1 + 65537**e) == 1

    print(json.dumps({
        "productExpansions": expansion_cases,
        "prescribedResidues": residual_cases,
        "squarefreePrimeProducts": prime_cases,
        "mandatorySimpleBinarySupply": simple_supply,
        "checkedFermatExponents": 128,
        "sampledDepths": [7, 40],
    }, indent=2))


if __name__ == "__main__":
    main()
