"""Independent arithmetic replay for the seventh Fermat pair."""
from collections import defaultdict
from math import gcd, isqrt, prod


P = 59649589127497217
Q = 5704689200685129054721
DIVISORS = {
    P: [(2, 9), (116503103764643, 1)],
    Q: [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)],
}
P_HOLES = [(0, 733), (1, 17), (2, 97), (3, 113), (6, 1409), (7, 257), (11, 12289), (15, 65537)]
Q_HOLES = [(0, 7), (1, 277), (2, 17), (5, 11329), (6, 769), (7, 257), (9, 13313), (15, 65537)]
BINARY_HOLES = [(7, 10753), (9, 18433), (15, 7681), (19, 19457), (71, 36353), (89, 45569), (101, 51713)]
LATER_BINARY = [(3328, 13313), (9472, 37889), (3072, 12289), (5120, 40961)]
SMALL_ALLOWED = {2, 3, 5, 7, 19, 31, 223, 607, 3967, 7933}


def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return [p for p, bit in enumerate(sieve) if bit]


def unsupported(r):
    return (r < 20699 and r not in SMALL_ALLOWED) or (5 < r <= 74991 and r % 3 == 2)


def assert_successor_valuation(base, exponent, prime, valuation):
    modulus = prime ** valuation
    assert pow(base, exponent, modulus) == modulus - 1
    modulus *= prime
    assert pow(base, exponent, modulus) != modulus - 1


def binary_period_scan(prime_list):
    result = defaultdict(list)
    for r in prime_list:
        if r > 74991:
            break
        if not unsupported(r) or (r - 1) % 256:
            continue
        remaining = order = r - 1
        divisors = []
        for p in prime_list:
            if p * p > remaining:
                break
            if remaining % p == 0:
                divisors.append(p)
                while remaining % p == 0:
                    remaining //= p
        if remaining > 1:
            divisors.append(remaining)
        for p in divisors:
            while order % p == 0 and pow(2, order // p, r) == 1:
                order //= p
        two_part = order & -order
        level = two_part.bit_length() - 2
        if level >= 7:
            result[level].append(order // two_part)
    minimal = {}
    for level, values in result.items():
        ds = []
        for d in sorted(values):
            if all(d % small for small in ds):
                ds.append(d)
        minimal[level] = ds
    return minimal


def main():
    assert P * Q == 2**128 + 1
    largest_factor = max(p for fs in DIVISORS.values() for p, _ in fs)
    trial_primes = primes(isqrt(largest_factor))
    assert binary_period_scan(trial_primes) == {
        7: [7, 9, 15, 19, 71, 89, 101], 8: [13, 37], 10: [3, 5],
    }
    order_checks = 0
    for base, modulus in ((P, Q), (Q, P)):
        rows = DIVISORS[modulus]
        assert prod(p**e for p, e in rows) == modulus - 1
        assert pow(base, modulus - 1, modulus) == 1
        for p, _ in rows:
            assert all(p % d for d in trial_primes if d * d <= p)
            assert gcd(pow(base, (modulus - 1) // p, modulus) - 1, modulus) == 1
            order_checks += 1

    assert ((Q - 1) // 2) % 1280 == 0 and ((Q - 1) // 2 // 1280) % 2 == 1
    assert pow(P, 1280, 15361) == 15360 and unsupported(15361)
    assert 223 + 1 == 2**5 * 7 and pow(Q, 1, 7) == 6
    assert 5 + 1 == 2 * 3 and 65537 % 3 == 2 and unsupported(65537)

    witnesses = [(P, 2**j, r) for j, r in P_HOLES]
    witnesses += [(Q, 2**j, r) for j, r in Q_HOLES]
    witnesses += [(2, 128 * d, r) for d, r in BINARY_HOLES]
    witnesses += [(2, exponent, r) for exponent, r in LATER_BINARY]
    assert all(unsupported(r) or (base == Q and exponent == 1 and r == 7)
               for base, exponent, r in witnesses)
    for base, exponent, r in witnesses:
        assert all(r % d for d in trial_primes if d * d <= r)
        for odd in range(1, 128, 2):
            assert pow(base, exponent * odd, r) == r - 1

    lifts = 0
    for p in (P, Q):
        for k in (1, 3, 5, p, 3 * p, p**2):
            valuation = 3 if k == p**2 else 2 if k % p == 0 else 1
            assert_successor_valuation(2, 128 * k, p, valuation)
            if p == P:
                assert_successor_valuation(Q, ((P - 1) // 2) * k, P, valuation)
                lifts += 1
            lifts += 1
    print(f"{order_checks} full-order witnesses and {64 * len(witnesses)} odd-multiple checks.")
    print(f"{lifts} independent prime-power lifting checks, including P and P squared multiples.")
    print("Complete low-prime scan finds minimal binary periods at levels 7, 8 and 10.")
    print(f"Reverse transfer first occurs at exponent {(P - 1) // 2}.")


if __name__ == "__main__":
    main()
