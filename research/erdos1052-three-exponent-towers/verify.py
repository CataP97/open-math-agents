"""Independent modular checks of the three-power source and its labels."""

from math import isqrt


def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def prime_factors(n):
    found = []
    d = 2
    while d <= isqrt(n):
        if n % d == 0:
            found.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return found + ([n] if n > 1 else [])


def order_three(p):
    order = p - 1
    for divisor in prime_factors(order):
        while order % divisor == 0 and pow(3, order // divisor, p) == 1:
            order //= divisor
    return order


def check_branch():
    excluded = (3, 5, 7, 11, 13, 17, 19)
    vetoes = (6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23,
              25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39)
    primes = [p for p in range(7, 850) if is_prime(p)]
    checks = 0
    smallest = None
    for u in range(1, 2000, 2):
        if not all(u % q for q in excluded):
            continue
        assert all((2*u) % (2*d) != d for d in vetoes)
        assert pow(9, u, 5) == 4 and pow(9, u, 25) != 24
        for p in primes:
            if pow(9, u, p) == p - 1:
                order = order_three(p)
                assert p >= 149 and order % 4 == 0 and order > 4
                assert u % (order // 4) == 0
                smallest = p if smallest is None else min(smallest, p)
            checks += 1
    assert smallest == 149 and pow(9, 37, 149) == 148
    print(f"{checks:,} restricted exponent/prime comparisons")


def check_towers():
    witnesses = {}
    for prime in (11, 13, 17, 19, 23, 29, 31, 37):
        for depth in (1, 2):
            level = prime**depth
            for multiple in range(1, 18000):
                p = 4*level*multiple + 1
                if pow(9, level, p) != p - 1 or not is_prime(p):
                    continue
                if pow(9, level // prime, p) == p - 1:
                    continue
                assert order_three(p) == 4*level
                witnesses[prime, depth] = p
                break
    assert witnesses[37, 1] == 149
    assert len(set(witnesses.values())) == len(witnesses)
    print(f"{len(witnesses)} explicit tower witnesses: {witnesses}")


if __name__ == "__main__":
    check_branch()
    check_towers()
