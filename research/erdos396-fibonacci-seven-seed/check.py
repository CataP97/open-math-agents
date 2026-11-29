"""Exact checks of the seven-row identities, periods, and seed budgets."""
from math import isqrt, prod

BASE = 317
STEP = 2520 * 2**13 * 3**22 * 5**3 * 7**5
SEEDS = {
    2: (14, 12382, (1, 0, 2, 0, 1, 0, 3), (2, 3, 4, 5, 7, 13, 14)),
    3: (23, 69744270897, (2, 0, 0, 1, 0, 0, 1), (14, 15, 21, 23)),
    5: (4, 546, (0, 1, 0, 0, 0, 0, 1), (2, 4)),
    7: (6, 106141, (1, 0, 0, 0, 0, 0, 0), (6,)),
}
IDENTITY = (1, 0, 0, 1)
TRACE_STEP = (3, -1, 1, 0)


def fib_pair(n):
    if not n:
        return 0, 1
    a, b = fib_pair(n//2)
    c, d = a * (2*b-a), a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def fib(n):
    return fib_pair(n)[0]


def lucas(n):
    a, b = fib_pair(n)
    return 2*b-a


def matrix_mul(x, y, mod):
    a, b, c, d = x
    e, f, g, h = y
    return ((a*e+b*g) % mod, (a*f+b*h) % mod,
            (c*e+d*g) % mod, (c*f+d*h) % mod)


def matrix_pow(n, mod):
    base, result = TRACE_STEP, IDENTITY
    while n:
        if n % 2:
            result = matrix_mul(result, base, mod)
        base = matrix_mul(base, base, mod)
        n //= 2
    return result


def endpoint_mod(m, mod):
    a, _, _, d = matrix_pow(m, mod)
    return (a+d+3) % mod


def val(n, p):
    assert n > 0
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def primes(upper):
    return [p for p in range(2, upper+1)
            if all(p % d for d in range(2, isqrt(p)+1))]


def rank(p):
    a, b = 0, 1
    for i in range(1, p+2):
        a, b = b, (a+b) % p
        if a == 0:
            return i
    raise AssertionError(p)


def factor_checks():
    checks = 0
    for m in range(1, 1000, 2):
        z = lucas(2*m)
        assert fib(4*m) == fib(2*m)*z
        assert fib(6*m) == fib(2*m)*(z-1)*(z+1)
        assert z+2 == 5*fib(m)**2
        assert z-2 == lucas(m)**2
        assert z+3 == lucas(m-1)*lucas(m+1)
        assert z-3 == 5*fib(m-1)*fib(m+1)
        checks += 6
    return checks


def progression_checks(bound=197, samples=256):
    assert BASE % 72 == 29 and BASE % 35 == 2
    assert STEP == 1361000551934081802240000
    z = lucas(2*BASE)+3
    for p, (b, r, rows, slots) in SEEDS.items():
        mod = p**b
        assert matrix_pow(120, p) == IDENTITY
        assert STEP % (120 * p**(b-1)) == 0
        assert matrix_pow(STEP, mod) == IDENTITY
        assert endpoint_mod(BASE, mod) == z % mod == r
        assert tuple(val(z-i, p) for i in range(7)) == rows
        assert tuple(j for j in range(1,b+1) if 2*(r % p**j) >= p**j) == slots
        assert max(rows) < b and len(slots) >= sum(rows)
    test_primes = primes(bound)
    ranks = 0
    for p in test_primes:
        if p <= 7:
            continue
        a = rank(p)
        sign = -1 if pow(5, (p-1)//2, p) == p-1 else 1
        assert (p-sign) % a == 0
        ranks += 1
    passed, seed_checks, outside_checks = 0, 0, 0
    for t in range(samples):
        m = BASE + STEP*t
        for p,(b,r,_,_) in SEEDS.items():
            assert endpoint_mod(m, p**b) == r
            seed_checks += 1
        rough = all(((m-1)*m*(m+1)) % q for q in test_primes if q > 3)
        if not rough:
            continue
        passed += 1
        for p in test_primes:
            if 7 < p < bound:
                assert endpoint_mod(m, p) not in range(7)
                outside_checks += 1
    assert passed > 0
    return ranks, seed_checks, passed, outside_checks


if __name__ == "__main__":
    print("Exact row identities:", factor_checks())
    print("Rank checks, seed residues, rough indices, outside-seed row checks:", progression_checks())
