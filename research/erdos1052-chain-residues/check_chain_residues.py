"""Independent arithmetic for fixed shifts, local counts and the chain product."""

from fractions import Fraction
from math import isqrt, prod


def primes_up_to(n):
    possible = bytearray(b'\x01')*(n+1)
    possible[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if possible[p]:
            possible[p*p:n+1:p] = b'\x00'*((n-p*p)//p+1)
    return [p for p in range(2, n+1) if possible[p]]


def forbidden_count_by_iteration(p, multiplier, length):
    starts = 0
    for x in range(p):
        q = x
        for _ in range(length):
            if q == 0:
                starts += 1
                break
            q = (multiplier*q-1) % p
    return starts


def order(a, p):
    q = a
    result = 1
    while q != 1:
        q = q*a % p
        result += 1
    return result


def check_local_counts():
    checks = 0
    for p in primes_up_to(43):
        for a in range(p):
            for length in range(0, p+6):
                actual = forbidden_count_by_iteration(p, a, length)
                if a == 0:
                    expected = min(1, length)
                elif a == 1:
                    expected = min(p, length)
                else:
                    expected = min(order(a, p), length)
                assert actual == expected
                assert (actual < p) == (a != 1 or length < p)
                checks += 1
    return checks


def check_admissible_exponents():
    checks = 0
    for t in (7, 11, 17, 23, 31, 43, 53):
        for length in range(t):
            for p in primes_up_to(67):
                multiplier = pow(2, t, p)
                assert forbidden_count_by_iteration(p, multiplier, length) < p
                checks += 1
    return checks


def chain(a, q, length):
    terms = []
    for _ in range(length):
        terms.append(q)
        q = a*q-1
    return terms


def check_products():
    checks = 0
    for a in range(2, 18):
        for q in range(3, 24):
            for length in range(1, 10):
                terms = chain(a, q, length)
                gain = prod(Fraction(r+1, r) for r in terms)
                low = Fraction(q+1, q)
                high = Fraction(q+1)/(q-Fraction(1, a-1))
                assert gain == Fraction(a**(length-1)*(q+1), terms[-1])
                assert low <= gain <= high
                assert high <= 1+Fraction(2, q-1)
                assert high-low <= Fraction(1, a-1)
                checks += 1
    return checks


def check_multiplier_bound():
    checked = 0
    for c in range(1, 17):
        for u in range(1, 2*c+1):
            for x in (4*c*(4*u+1), 12*c*(4*u+1)):
                gain = Fraction(2*c*x, u*(x+1))
                for q in range(3, 49):
                    if Fraction(q+1, q) > gain:
                        continue
                    for a in (2, 3, 4, 8, 16, 32, 64, 128, 256):
                        if gain <= Fraction(q+1)/(q-Fraction(1, a-1)):
                            assert a <= 2*u*(4*u+1)+1
                            checked += 1
    return checked


def find_prime_example():
    starts = primes_up_to(20_000)
    trial = primes_up_to(isqrt(128**3*starts[-1]))
    for q in starts:
        terms = chain(128, q, 4)
        if all(all(r % p != 0 for p in trial if p*p <= r) for r in terms[1:]):
            return terms
    raise AssertionError("expected a four-vertex example")


if __name__ == "__main__":
    print(f"Local counts checked: {check_local_counts():,}")
    print(f"All-prime admissibility samples: {check_admissible_exponents():,}")
    print(f"Telescoping products checked: {check_products():,}")
    print(f"Feasible multiplier inequalities checked: {check_multiplier_bound():,}")
    print("Four-vertex prime example at t=7:", find_prime_example())
