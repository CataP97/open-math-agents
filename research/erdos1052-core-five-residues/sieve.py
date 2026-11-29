"""Find prime exponent divisors excluded by seed factors of residue 5 modulo 12."""

from argparse import ArgumentParser
from math import isqrt


def prime_mask(limit):
    table = bytearray(b"\1") * (limit + 1)
    table[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p:limit + 1:p] = b"\0" * ((limit - p*p)//p + 1)
    return table


def distinct_factors(n, small_primes):
    for p in small_primes:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def excluded_pairs(limit, minimum):
    primes = prime_mask(limit)
    small_primes = [p for p in range(2, isqrt(limit) + 1) if primes[p]]
    witnesses = {}
    for seed_prime in range(17, limit + 1, 12):
        if not primes[seed_prime]:
            continue
        for q in distinct_factors((seed_prime - 1)//4, small_primes):
            if q >= minimum and q % 2 and pow(-4, q, seed_prime) == 1:
                witnesses.setdefault(q, seed_prime)
    return sorted(witnesses.items())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prime-limit", type=int, default=2_000_000)
    parser.add_argument("--minimum", type=int, default=421)
    parser.add_argument("--list", action="store_true", help="print the excluded q and witness prime")
    args = parser.parse_args()
    if args.prime_limit < 17 or args.minimum < 3:
        parser.error("prime limit must be at least 17 and minimum at least 3")
    pairs = excluded_pairs(args.prime_limit, args.minimum)
    for q, p in pairs:
        assert all(q % d for d in range(2, isqrt(q) + 1))
        assert all(p % d for d in range(2, isqrt(p) + 1))
        assert p % 12 == 5 and pow(2, 2*q, p) == p - 1
    print(f"Excluded prime divisors of a/2: {len(pairs):,}")
    print(f"At least 4001: {sum(q > 4000 for q, _ in pairs):,}")
    if pairs:
        print(f"First pair: {pairs[0]}; last pair: {pairs[-1]}")
    if args.list:
        print("q,seed_prime")
        for q, p in pairs:
            print(f"{q},{p}")


if __name__ == "__main__":
    main()
