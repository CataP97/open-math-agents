"""Independent finite checks of exponent reduction and local prime supplies."""

from math import gcd, isqrt, prod


def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % p for p in range(3, isqrt(n) + 1, 2))


def check_exponents():
    primes = [n for n in range(3, 600) if is_prime(n)]
    mersennes = [(k, (1 << k) - 1) for k in (2, 3, 5, 7, 13, 17, 19)]
    witnesses = {}
    checks = 0
    for k, p in mersennes:
        m = (p - 1) // 2
        for q in primes:
            for e in range(1, 42):
                g = gcd(e, m)
                yes = pow(q, e, p) == p - 1
                assert yes == (e % 2 == 1 and pow(q, g, p) == p - 1)
                if yes and pow(q, e, p*p) != p*p - 1:
                    assert e % p and pow(q, g, p*p) != p*p - 1
                    if q >= 128 and q % 3 == 1 and (q + 1) % p:
                        witnesses.setdefault(k, (q, e, g))
                checks += 1
        assert all(pow(2, a, p) != p - 1 for a in range(0, 4*k + 1, 4))
    assert witnesses[3] == (157, 3, 3)
    print(f"{checks:,} source exponent comparisons")
    print(f"nonlinear (k: source, exponent, reduced exponent) {witnesses}")


def check_progressions():
    for sinks in ((7,), (7, 31), (7, 31, 127), (3, 7, 31, 127)):
        a = 2*prod(sinks)
        modulus = 3*a*a
        found = []
        for t in range(150):
            q = a - 1 + t*modulus
            if not is_prime(q):
                continue
            assert q % 3 == (2 if 3 in sinks else 1) and (q + 1) % 4 == 2
            assert all((q + 1) % p == 0 and (q + 1) % (p*p) != 0 for p in sinks)
            found.append(q)
            if len(found) == 3:
                break
        assert len(found) == 3, sinks
        print(f"three prime sources for {sinks}: {found}")


if __name__ == "__main__":
    check_exponents()
    check_progressions()
