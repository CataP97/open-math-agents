"""Check the small-exponent rational certificates and local factors."""

from fractions import Fraction
from math import isqrt


SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
CERTIFICATES = (
    (2, Fraction(9, 8), Fraction(9, 10), Fraction(200, 147)),
    (6, Fraction(19, 18), Fraction(19, 20), Fraction(351360, 187187)),
    (10, Fraction(29, 28), Fraction(31, 32), Fraction(15501312, 7858675)),
)


def valuation(value, prime):
    exponent = 0
    while value % prime == 0:
        exponent += 1
        value //= prime
    return exponent


def reserve(p, a, binary_price, repeat_price):
    if p not in SMALL_PRIMES:
        return Fraction(1)
    minimum = valuation(1 + 2**a, p)
    options = [(1 + Fraction(1, p*p)) / (binary_price * repeat_price)]
    if minimum <= 1:
        options.append((1 + Fraction(1, p)) / binary_price**valuation(1 + p, 2))
    if minimum == 0:
        options.append(Fraction(1))
    return max(options)


def check():
    prime_candidates = [p for p in range(3, 401, 2)
                        if all(p % d for d in range(3, isqrt(p) + 1, 2))]
    assert tuple(p for p in prime_candidates if p < 53) == SMALL_PRIMES
    comparisons = 0
    for a, binary_price, repeat_price, target_bound in CERTIFICATES:
        cap = binary_price**(a + 1) * repeat_price**2
        for prime in SMALL_PRIMES:
            cap *= reserve(prime, a, binary_price, repeat_price)
        required = Fraction(2**(a + 1), 1 + 2**a)
        assert cap == target_bound and cap < required
        print(f"a={a}: {cap} < {required}")

        for p in prime_candidates:
            minimum = valuation(1 + 2**a, p)
            for e in range(minimum, 13):
                ratio = Fraction(1) if e == 0 else 1 + Fraction(1, p**e)
                cost = 0 if e == 0 else valuation(1 + p**e, 2)
                bound = (binary_price**cost * repeat_price**(e >= 2) *
                         reserve(p, a, binary_price, repeat_price))
                assert ratio <= bound
                comparisons += 1
    for a in range(2000):
        assert (pow(2, a, 25) == 24) == (a % 20 == 10)
        if a % 20 == 10:
            assert pow(2, a, 41) == 40
    print(f"Local comparisons: {comparisons:,}")
    print("Seed congruence comparisons: 2,000")


if __name__ == "__main__":
    check()
