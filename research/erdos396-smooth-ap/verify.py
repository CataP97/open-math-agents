"""Independent checks of the progression-count argument."""

from itertools import product
from math import isqrt


def endpoint(modulus, t):
    return modulus * (t + 1) - 1


def supply(n, p):
    twice = 2 * n
    carries = 0
    while n:
        twice //= p
        n //= p
        carries += twice - 2 * n
    return carries


def check_periods():
    samples = 0
    for p in (3, 5, 7, 11, 17):
        for width in (1, p - 1):
            for depth in range(3):
                period = p**(depth + 1)
                residues = {
                    i + sum(digit * p**j for j, digit in enumerate(digits, start=1))
                    for i in range(width)
                    for digits in product(range((p + 1) // 2), repeat=depth)
                }
                assert len(residues) == width * ((p + 1) // 2)**depth
                for modulus in (2**20, 2**12 * 3**9):
                    if modulus % p == 0:
                        continue
                    cutoff = 2 * period + 7
                    images = {endpoint(modulus, t) % period for t in range(period)}
                    assert len(images) == period
                    failures = 0
                    for t in range(cutoff):
                        n = endpoint(modulus, t)
                        if n % p < width and supply(n, p) == 0:
                            assert n % period in residues
                            failures += 1
                        samples += 1
                    assert period * failures <= 2 * cutoff * len(residues)
    print(f"{samples:,} prime/parameter comparisons in complete and partial periods")


def prime_factors(n):
    primes = set()
    for p in range(2, isqrt(n) + 1):
        while n % p == 0:
            n //= p
            primes.add(p)
    if n > 1:
        primes.add(n)
    return primes


def check_tails():
    samples = 0
    for modulus, width, cutoff, bound in ((8, 2, 1500, 3), (27, 4, 3000, 5), (32, 7, 3200, 7)):
        for exponent in (2, 3, 4):
            full = set()
            moving = set()
            tail = set()
            for t in range(cutoff):
                n = endpoint(modulus, t)
                demanded = set.union(*(prime_factors(n - i) for i in range(width)))
                failing = {p for p in demanded if p > bound and supply(n, p) == 0}
                if not failing:
                    full.add(t)
                if all(p**exponent <= cutoff for p in failing):
                    moving.add(t)
                if any(p**exponent <= cutoff for p in failing):
                    tail.add(t)
                samples += 1
            assert full <= moving
            assert moving - full == moving & tail
            weight = max(exponent**2, 2**((exponent - 1) // 2))
            assert weight * len(tail) <= 208 * cutoff * width
    print(f"{samples:,} moving-cutoff classifications by independent factorization")


def check_large_cutoffs():
    samples = 0
    for top in (17, 31, 101, 257):
        for exponent in (2, 5, 11, 23, 48, 95):
            for bound in (2, 7, 13):
                cutoff = top**exponent
                width = bound
                cover = 0
                for p in range(bound + 1, top + 1):
                    if prime_factors(p) != {p}:
                        continue
                    period, depth = p, 0
                    while period * p <= cutoff:
                        period *= p
                        depth += 1
                    cover += (cutoff // period + 1) * width * ((p + 1) // 2)**depth
                weight = max(exponent**2, 2**((exponent - 1) // 2))
                assert weight * cover <= 208 * cutoff * width
                samples += 1
    print(f"{samples} very large cutoffs checked by summing finite residue covers")


if __name__ == "__main__":
    check_periods()
    check_tails()
    check_large_cutoffs()
