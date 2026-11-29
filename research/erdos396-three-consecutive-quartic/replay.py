"""Replay the checked three-row factorization, carry intervals, and CRT classes."""
from math import comb, isqrt, prod


def endpoint(u):
    return (u*u - 4) * (u*u - 3) // 6


def factors(n):
    """Yield the distinct primes of a positive integer."""
    div = 2
    while div * div <= n:
        if n % div == 0:
            yield div
            while n % div == 0:
                n //= div
        div = 3 if div == 2 else div + 2
    if n > 1:
        yield n


def valuation(n, p):
    count = 0
    while n % p == 0:
        count += 1
        n //= p
    return count


def carries(n, p):
    carry = count = 0
    while n:
        n, digit = divmod(n, p)
        carry = (carry + 2*digit) // p
        count += carry
    return count


def rows(u):
    n = endpoint(u)
    square = u*u
    return n, ((square-3, square-4), (square-6, square-1), (square-7, square))


sample = endpoint(15)
assert sample == 8177
assert comb(2*sample, sample) % prod(sample-i for i in range(3)) == 0
obstruction = endpoint(21)
assert obstruction == 31901 and (obstruction-2) % 31 == 0 and carries(obstruction, 31) == 0
counts = [0, 0, 0]
for u in range(3, 7203, 6):
    n, three = rows(u)
    whole = prod(n-i for i in range(3))
    for i, (active, other) in enumerate(three):
        assert 6*(n-i) == active*other
        assert all(p <= u+2 for p in factors(other))
        for p in factors(active):
            if p <= 2*u:
                continue
            l = active // p
            m = (n-i) // p
            assert 4*l < p and p*m+i == n
            y = (6*p-l, 3*p+5*l, 4*p+7*l)[i]
            assert 3*p <= y < 6*p and 6*(m%p) == y
            assert valuation(whole, p) == 1 <= carries(n, p)
            counts[i] += 1

A = 600000
fixed_checks = 0
for bound in (5, 23, 83):
    primes = [p for p in range(2, bound+1) if all(p%d for d in range(2, isqrt(p)+1))]
    W = prod(p for p in primes if p >= 7)
    t0 = (2 * pow(W, -1, A) % A) * W
    for lower in (10**6, 10**50):
        u = 6*(t0 + A*W*(lower+3))+3
        n = endpoint(u)
        assert n >= u >= lower and u%6 == 3
        whole = prod(n-i for i in range(3))
        for p in primes:
            assert valuation(whole, p) <= carries(n, p)
            fixed_checks += 1
print(f"Checked 1200 parameters and {sum(counts)} high-prime cases across the three rows {counts}.")
print(f"Verified {fixed_checks} prime comparisons across six CRT parameters and exact divisibility at 8177.")
