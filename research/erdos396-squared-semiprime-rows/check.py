"""Exact integer checks for the squared semiprime carry conditions."""
from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from audit_witness import binomial_valuation, small_primes


def four_slots(c, p, q):
    return all(2 * (c * cofactor**2 % base**j) >= base**j
               for base, cofactor in ((p, q), (q, p)) for j in (1, 2))


def ratio_bands(c):
    bands = []
    for k in range(c):
        for j in range(c, 2 * c*c):
            lo = max(Fraction(2*j+1, 2*c), Fraction(c, k+1))
            hi = min(Fraction(j+1, c), Fraction(2*c, 2*k+1))
            if lo < hi:
                bands.append((lo, hi))
    return bands


def replay_pairs(limit):
    flags = bytearray([1]) * (2 * limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(2 * limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((2 * limit - p*p) // p + 1)
    examples = []
    for p in range(113, limit + 1, 720):
        if not flags[p]:
            continue
        lo = (4 * p + 2) // 3
        hi = min(67 * p // 50, (4 * p + isqrt(p // 10)) // 3)
        for q in range(lo + (151 - lo) % 720, hi + 1, 720):
            if not flags[q]:
                continue
            assert q > p and 0 <= 3*q - 4*p and 10 * (3*q - 4*p)**2 <= p
            square = (p * q)**2
            assert four_slots(1, p, q) and four_slots(5, p, q)
            supplies = tuple(
                (binomial_valuation(c * square + i, p), binomial_valuation(c * square + i, q))
                for c, i in ((1, 5), (5, 1))
            )
            assert min(sum(supplies, ())) >= 2
            assert (5 * square + 1) % 25 == 21
            assert binomial_valuation(5 * square + 1, 5) >= 1
            examples.append((p, q))
    assert examples[0] == (113, 151)
    return examples


def main():
    shift_checks = 0
    for p, t, x in product(small_primes(19), range(1, 5), range(151)):
        for i in range((p + 1) // 2):
            assert 2*i < p
            assert binomial_valuation(p**t * x + i, p) == binomial_valuation(x, p)
            shift_checks += 1

    carry_checks = 0
    for p, q in combinations(small_primes(430), 2):
        for c, i in product(range(1, 9), (0, 1, 5, 17)):
            if p <= max(4 * c*c, 2*i):
                continue
            n = c * (p*q)**2 + i
            exact = min(binomial_valuation(n, p), binomial_valuation(n, q)) >= 2
            assert four_slots(c, p, q) == exact
            carry_checks += 1

    assert ratio_bands(1) == [(Fraction(3, 2), Fraction(2))]
    assert len(ratio_bands(5)) == 34
    pairs = replay_pairs(2_000_000)
    print(f"Verified {shift_checks} low blocks and {carry_checks} square-row tests")
    print(f"Verified both row divisibilities for {len(pairs)} pairs up to p=2000000")
    print(f"First and last checked pairs {pairs[0]} and {pairs[-1]}")


if __name__ == "__main__":
    main()
