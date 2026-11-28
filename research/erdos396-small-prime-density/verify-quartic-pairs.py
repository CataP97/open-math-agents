"""Independent integer checks of the quartic factorization and carry."""

from itertools import count
from math import isqrt


def factors(value):
    for prime in count(2):
        if prime * prime > value:
            break
        if value % prime == 0:
            yield prime
            while value % prime == 0:
                value //= prime
    if value > 1:
        yield value


def endpoint(t):
    return ((t * t - 69) ** 2 - 16) // 128


def main():
    checks = 0
    for t in range(11, 226, 2):
        n = endpoint(t)
        offsets = (0, 3, 10) if t * t % 16 == 1 else (1, 6, 15)
        for i in offsets:
            d = isqrt(1 + 8 * i)
            a = (t * t - 69 + 4 * d) // 16
            b = (t * t - 69 - 4 * d) // 8
            assert d * d == 1 + 8 * i
            assert a * b + i == n and 2 * a == b + d and b % 2 == 1
            for p in factors(n - i):
                if p > 34 and p * p > 2 * t * t:
                    assert (n - i) % (p * p)
                    assert 2 * ((n - i) // p % p) >= p
                    assert 2 * (n % (p * p)) >= p * p
                    checks += 1

    # The unselected offset zero at t=19 has a large prime with no carry.
    n, p = endpoint(19), 37
    assert n == 666 and n % p == 0 and p * p > 2 * n
    print(f"108 parameters, 324 selected offsets, {checks} large-prime checks")


if __name__ == "__main__":
    main()
