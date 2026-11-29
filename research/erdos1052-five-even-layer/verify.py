"""Independently check the valuation, order, and supply consequences."""

from math import isqrt, prod


def is_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def order(q, p):
    power = q % p
    exponent = 1
    while power != 1:
        power = power * q % p
        exponent += 1
    return exponent


def factor(n):
    factors = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = valuation(n, d)
            factors[d] = e
            n //= d**e
        d += 1
    if n > 1:
        factors[n] = 1
    return factors


def check_source(p, q, e):
    d = order(q, p) // 2
    assert d > 0 and order(q, p) == 2*d
    assert (p-1) % (2*d) == 0 and e % (2*d) == d
    assert pow(q, d, p) == p-1
    observed = valuation(q**e+1, p)
    expected = valuation(q**(p-1)-1, p) + valuation(e, p)
    assert observed == expected
    assert (observed == 1) == (pow(q, p-1, p*p) != 1 and e % p != 0)
    square = pow(q, p//2, p) == 1
    if p % 4 == 1 and e % 2 == 1:
        assert square
        if q == 5:
            assert p % 5 in (1, 4)
    if p % 8 == 5 and e % 2 == 0:
        assert e % 4 == 2 and not square


def main():
    primes = [p for p in range(3, 350) if is_prime(p)]
    source_checks = 0
    for p in primes:
        for q in range(2, 66):
            for e in range(1, 85):
                if pow(q, e, p) == p-1:
                    check_source(p, q, e)
                    source_checks += 1

    binary_checks = 0
    for p in primes:
        for u in range(1, 151, 2):
            if pow(2, 2*u, p) == p-1:
                d = order(2, p) // 4
                assert p % 4 == 1 and order(2, p) == 4*d
                assert d % 2 == 1 and u % d == 0
                assert pow(2, 2*d, p) == p-1
                binary_checks += 1

    # Separately exercise the exponent-divisibility and Wieferich alternatives.
    for p, a, multiple, wieferich in [(13, 78, True, False), (1093, 182, False, True)]:
        assert is_prime(p) and a % 4 == 2 and pow(2, a, p*p) == p*p-1
        assert (a % p == 0) == multiple
        assert (pow(2, p-1, p*p) == 1) == wieferich
        check_source(p, 2, a)

    balance_checks = 0
    for n in [6, 60, 90, 87360, 146361946186458562560000]:
        f = factor(n)
        assert prod(q**e+1 for q, e in f.items()) == 2*n
        for p in f:
            if p == 2:
                continue
            supplies = sum(
                valuation(q**(p-1)-1, p) + valuation(e, p)
                for q, e in f.items() if pow(q, e, p) == p-1
            )
            assert supplies == f[p]
            balance_checks += 1

    witnesses = 0
    for p in range(53, 7000, 120):
        if not is_prime(p):
            continue
        assert p//2 % 4 == 2 and pow(2, p//2, p) == p-1
        r = next(x for x in range(1, p) if x*x % p == p-1)
        q = next(r+k*p for k in range(1, 4000)
                 if (r+k*p) % 3 == 2 and is_prime(r+k*p))
        assert q > p and q % 3 == 2 and pow(q, 2, p) == p-1
        assert pow(q, p//2, p) == p-1
        witnesses += 1

    print(f"{source_checks} valuations, {binary_checks} binary layers, "
          f"{balance_checks} balances, {witnesses} local witnesses, 2 square cases")


if __name__ == "__main__":
    main()
