"""Independently audit the published Lucas witness without executing its code."""
import argparse
import ast
from collections import Counter
from math import isqrt, prod
from pathlib import Path
import re


def fib_lucas(index):
    first, second = 0, 1
    for _ in range(index):
        first, second = second, first + second
    return first, 2 * second - first


def valuation(n, p):
    count = 0
    while n and n % p == 0:
        n //= p
        count += 1
    return count


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def binomial_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def digit_carries(n, p):
    count = incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (2 * digit + incoming) // p
        count += incoming
    return count


def small_primes(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def audit(source):
    proven = set(small_primes(13))
    proofs = 0
    for match in re.finditer(r"^  certified (\d+) (\d+) (\d+) (\[[\d, ]+\])", source, re.M):
        p, base, _, components = match.groups()
        p, base = int(p), int(base)
        prime_factors = ast.literal_eval(components)
        assert set(prime_factors) <= proven
        assert prod(prime_factors) == p - 1 and pow(base, p - 1, p) == 1
        assert all(pow(base, (p - 1) // q, p) != 1 for q in set(prime_factors))
        proven.add(p)
        proofs += 1
    entries = ast.literal_eval(re.search(r"private def factors : List .*? := (\[.*?\])", source, re.S)[1])
    full = dict(entries)
    assert len(full) == len(entries) == 127
    assert all(p in proven and e > 0 for p, e in entries)

    f, l = fib_lucas(665)
    n = l * l + 5
    assert n == fib_lucas(1330)[1] + 3 == int(re.search(r"def n : ℕ := (\d+)", source)[1])
    assert n - 1 == 5 * f * f and n - 5 == l * l
    rows = []
    total = Counter()
    for offset in range(7):
        value = n - offset
        factors = {}
        for p in full:
            e = valuation(value, p)
            if e:
                factors[p] = e
        assert prod(p**e for p, e in factors.items()) == value
        total.update(factors)
        rows.append(factors)
    assert total == full
    assert prod(p**e for p, e in full.items()) == 25 * prod(
        fib_lucas(index)[0] for index in (2660, 3990, 1328, 1332)
    )
    tight = []
    for p, e in entries:
        supply = binomial_valuation(n, p)
        assert supply == digit_carries(n, p) >= e
        if supply == e:
            tight.append(p)
    assert len(tight) == 7
    print(f"Audited {proofs} Lucas certificates and 127 prime valuations")
    print(f"Endpoint digits {len(str(n))}, tight primes {tight}")
    for offset in (1, 5):
        factors = rows[offset]
        largest = max(factors)
        print(f"Square row {offset}: {len(factors)} primes, largest {len(str(largest))} digits")
    candidates = sorted(set(full) | set(small_primes(10000)))
    for end, label in ((n, "n"), (n + 1, "n+1")):
        fails = []
        for p in candidates:
            demand = sum(valuation(end - i, p) for i in range(8))
            supply = binomial_valuation(end, p) if demand else 0
            if supply < demand:
                fails.append((p, demand, supply))
        print(f"Length eight ending at {label}: {len(fails)} checked failures, first {fails[:3]}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("lean_source", type=Path)
    args = parser.parse_args()
    audit(args.lean_source.read_text())


if __name__ == "__main__":
    main()
