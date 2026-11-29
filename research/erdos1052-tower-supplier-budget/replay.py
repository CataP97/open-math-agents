"""Independent small-parameter replay of the seed layers and supplier exclusion."""
from collections import Counter
from math import isqrt, prod
import json


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for div in range(2, isqrt(limit) + 1):
        if sieve[div]:
            start = div * div
            sieve[start::div] = bytes(1 + (limit - start) // div)
    return [i for i, prime in enumerate(sieve) if prime]


def factor(value, primes):
    result = {}
    for p in primes:
        if p * p > value:
            break
        if value % p == 0:
            result[p] = 0
            while value % p == 0:
                result[p] += 1
                value //= p
    if value > 1:
        assert value <= primes[-1] ** 2
        result[value] = 1
    return result


def replay():
    limit = 250_000
    primes = primes_through(limit)
    counts = Counter()
    for p in (3, 5, 7, 11, 13):
        candidates = [q for q in primes if q > p and q % p == 1]
        for b in range(1, 9):
            for h in range(1, 7):
                a = b * p**h
                if a > 180:
                    continue
                counts['tower parameter tuples'] += 1
                used = set()
                first = 2 if b == 1 and p == 3 else 1
                for j in range(first, h + 1):
                    counts['nonexceptional layers'] += 1
                    x = -2**b
                    qs = [
                        q for q in candidates
                        if pow(x, p**j, q) == 1 and pow(x, p**(j - 1), q) != 1
                    ]
                    if qs:
                        counts['layers with a witnessed prime below cutoff'] += 1
                    assert used.isdisjoint(qs)
                    used.update(qs)
                    for q in qs:
                        assert (q - 1) % p**j == 0 and pow(2, a, q) == q - 1
                        assert all((pow(q, e, p) + 1) % p for e in range(12))
                        counts['witnessed prime occurrences'] += 1
    assert pow(-2, 3, 3) == pow(-2, 1, 3) == 1
    assert all((2**3 + 1) % q for q in primes if q != 3)
    for n in (6, 60, 90, 87_360, 146_361_946_186_458_562_560_000):
        fn = factor(n, primes)
        assert prod(p**e for p, e in fn.items()) == n
        assert prod(p**e + 1 for p, e in fn.items()) == 2*n
        a = fn[2]
        F = 2**a + 1
        support = set(fn) - {2}
        assert n % F == 0 and len(support) <= a + 1
        for p in factor(F, primes):
            layer = {q for q in factor(F, primes) if (q - 1) % p == 0}
            suppliers = {q for q in support if (pow(q, fn[q], p) + 1) % p == 0}
            h = factor(a, primes).get(p, 0)
            exceptional = int(p == 3 and a == 3**h)
            assert max(0, h - exceptional) <= len(layer)
            assert layer.isdisjoint(suppliers) and p not in layer | suppliers
            assert layer | suppliers | {p} <= support
            counts['shared-prime checks on exact unitary examples'] += 1
        counts['exact unitary examples'] += 1
    assert counts['witnessed prime occurrences'] > 100
    print(json.dumps({'prime_cutoff': limit, **counts}, indent=2, sort_keys=True))


if __name__ == '__main__':
    replay()
