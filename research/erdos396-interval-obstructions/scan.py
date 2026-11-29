"""Search around the checked 18-factor witness for a 19-factor endpoint."""
import argparse
from collections import Counter
import json
from math import isqrt, prod
from pathlib import Path

from factor_tools import N, carry_count, cutoff, factor, probably_prime, v_factorial

ROOT = Path(__file__).resolve().parent
WIDTH = 19


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p*p
            sieve[start::p] = bytes(1 + (limit - start) // p)
    return [p for p, prime in enumerate(sieve) if prime]


def zero_window(p, x):
    """A positive margin in every carry level certifies the whole window."""
    if p <= 2*(WIDTH - 1):
        return False
    period = p
    while period <= 2*(x + WIDTH - 1):
        if 2*(x % period + WIDTH - 1) >= period:
            return False
        period *= p
    return True


def scan(radius):
    start, end = N - radius, N + radius
    terms = range(start - WIDTH + 1, end + 1)
    base = terms.start
    cofactor = [x for x in terms]
    factors = {x: Counter() for x in terms}
    all_known = set()
    blocks = {}
    unresolved = set(range(start, end + 1))
    singles = {}
    possible = []
    full = 0

    def register(x):
        good = [p for p in factors[x] if zero_window(p, x)]
        if good:
            p = min(good)
            assert x % p == 0
            assert all(
                carry_count(p, n) == v_factorial(p, 2*n) - 2*v_factorial(p, n) == 0
                for n in range(x, x + WIDTH)
            )
            blocks[x] = p
            unresolved.difference_update(range(x, x + WIDTH))

    for p in primes_through(20_000):
        for x in range(base + (-base) % p, end + 1, p):
            offset = x - base
            while cofactor[offset] % p == 0:
                cofactor[offset] //= p
                factors[x][p] += 1
    for x in terms:
        remaining = cofactor[x - base]
        if remaining == 1 or probably_prime(remaining):
            if remaining != 1:
                factors[x][remaining] += 1
            all_known.add(x)
        register(x)
    print(f'Initial interval coverage {2*radius+1-len(unresolved)} of {2*radius+1}', flush=True)

    def finish_term(x):
        nonlocal full
        assert x not in all_known
        factors[x].update(factor(cofactor[x - base]))
        assert prod(p**e for p, e in factors[x].items()) == x
        all_known.add(x)
        full += 1
        register(x)

    for n in range(start, end + 1):
        if n not in unresolved:
            continue
        window = range(n - WIDTH + 1, n + 1)
        candidates = sorted((x for x in window if x not in all_known),
                            key=lambda x: (cofactor[x - base].bit_length(), x))
        for x in candidates:
            finish_term(x)
            if n not in unresolved:
                break
        if n not in unresolved:
            continue
        demand = sum((factors[x] for x in window), Counter())
        failures = []
        for p, exponent in demand.items():
            carries = carry_count(p, n)
            assert carries == v_factorial(p, 2*n) - 2*v_factorial(p, n)
            if carries < exponent:
                failures.append((p, exponent, carries))
        if failures:
            p, exponent, carries = min(failures)
            singles[n] = {'p': p, 'demand': exponent, 'carry': carries, 'cutoff': cutoff(p, n)}
        else:
            possible.append(n)
    intervals = []
    n = start
    while n <= end:
        witnesses = [x for x in range(n - WIDTH + 1, n + 1) if x in blocks]
        if witnesses:
            x = max(witnesses)
            p = blocks[x]
            length = min(end, x + WIDTH - 1) - n + 1
            intervals.append({'begin': n, 'length': length, 'factor': x, 'p': p,
                              'cutoff': cutoff(p, x + WIDTH - 1)})
            n += length
        else:
            assert n in singles or n in possible
            n += 1
    assert sum(entry['length'] for entry in intervals) + len(singles) + len(possible) == 2*radius+1
    result = {'center': N, 'radius': radius, 'width': WIDTH, 'intervals': intervals,
              'singles': [{'n': n, **proof} for n, proof in sorted(singles.items())],
              'possible': possible, 'full_factorizations_after_sieve': full}
    (ROOT / 'scan.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'endpoints': 2*radius+1, 'covered_intervals': len(intervals),
                      'isolated_failures': len(singles), 'possible': possible,
                      'full_factorizations_after_sieve': full}, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radius', type=int, default=1_024)
    scan(parser.parse_args().radius)
