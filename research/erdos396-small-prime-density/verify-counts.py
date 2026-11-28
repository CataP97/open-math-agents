"""Independently enumerate root classes, carries, and square demands."""

from math import isqrt


def demand(n, w, p):
    total = 0
    for k in range(n-w+1, n+1):
        while k % p == 0:
            total += 1
            k //= p
    return total


def carries(n, p):
    incoming = total = 0
    while n:
        n, digit = divmod(n, p)
        incoming = int(2*digit + incoming >= p)
        total += incoming
    return total


def quadratic(a, b, c):
    return lambda t: a*t*t+b*t+c


def check(a, b, c, w, p, digits, n):
    assert all(p % q for q in range(2, isqrt(p)+1))
    assert p >= w and c >= w and a % p
    f = quadratic(a, b, c)
    roots = [r for r in range(p) if f(r) % p < w]
    assert len(roots) <= 2*w
    modulus = p**digits
    for r in roots:
        assert (2*a*r+b) % p
        quotients = {f(r+p*u)//p % modulus for u in range(modulus)}
        assert len(quotients) == modulus
    simple = square = 0
    for t in range(n):
        endpoint = f(t)
        requested = demand(endpoint, w, p)
        if requested == 1 and carries(endpoint, p) == 0:
            simple += 1
            assert t % p in roots
        if requested >= 2:
            square += 1
            assert (endpoint//p) % p == 0
    assert simple * p**(digits+1) <= 4*n*w*((p+1)//2)**digits
    assert square * p**2 <= 4*n*w
    print(f"p={p}, N={n}, root classes={len(roots)}, "
          f"single-copy failures={simple}, square demands={square}")


if __name__ == "__main__":
    for example in (
        (1, 1, 2, 1, 5, 2, 142),
        (1, 1, 2, 2, 11, 2, 1468),
        (1, 1, 20, 5, 83, 1, 7889),
        (1, 1, 20, 5, 89, 1, 8921),
    ):
        check(*example)
