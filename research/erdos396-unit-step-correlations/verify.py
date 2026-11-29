"""Cross-check the comparison using integer binomials and Legendre valuations."""

from functools import cache
from math import comb, isqrt, prod
from random import Random


@cache
def factors(n):
    found = {}
    p = 2
    while p <= isqrt(n):
        while n % p == 0:
            found[p] = found.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        found[n] = 1
    return found


def valuation(n, prime):
    power = 0
    while n % prime == 0:
        n //= prime
        power += 1
    return power


def supply(n, prime):
    total = 0
    twice = 2 * n
    while n:
        twice //= prime
        n //= prime
        total += twice - 2 * n
    return total


def check_small():
    binomials = [comb(2 * n, n) for n in range(512)]
    examples = {}
    checks = 0
    for width in range(1, 7):
        for n in range(width, len(binomials)):
            small_primes = [p for p in range(2, 2 * width + 1) if factors(p) == {p: 1}]
            window = prod(n - i for i in range(width))
            good = all(
                valuation(window, p) <= valuation(binomials[n], p)
                and all(valuation(n - i, p) <= valuation(binomials[n - i], p)
                        for i in range(width))
                for p in small_primes
            )
            for mask in range(1 << width):
                pattern = [i for i in range(width) if (mask >> i) & 1]
                endpoint = binomials[n] % prod(n - i for i in pattern) == 0
                centered = all(binomials[n - i] % (n - i) == 0 for i in pattern)
                if good:
                    assert endpoint == centered, (n, width, pattern)
                    checks += 1
                elif endpoint != centered:
                    examples.setdefault((endpoint, centered), (n, width, pattern))
    assert len(examples) == 2
    print(f"{checks:,} pattern comparisons against explicit binomial coefficients")
    for pair, example in sorted(examples.items()):
        print(f"endpoint/centered {pair}: n, w, offsets = {example}")


def check_large_primes():
    random = Random(396)
    checks = 0
    for _ in range(8000):
        width = random.randint(1, 30)
        n = random.randint(width, 10**6)
        pattern = [i for i in range(width) if random.randrange(2)]
        demands = {}
        for i in pattern:
            for p, power in factors(n - i).items():
                if p > 2 * width:
                    assert p not in demands, (n, width, i, p)
                    demands[p] = (i, power)
        for p, (i, power) in demands.items():
            endpoint = supply(n, p)
            centered = supply(n - i, p)
            assert endpoint == centered, (n, width, i, p, power)
            checks += 1
    print(f"{checks:,} demanded large-prime supply comparisons by Legendre's formula")


def check_power_bounds():
    digit_checks = 0
    for p, b in ((2, 7), (3, 7), (5, 5), (7, 5)):
        total_weight = 0
        for n in range(p**b):
            rest = n
            weight = 1
            for _ in range(b):
                rest, digit = divmod(rest, p)
                weight *= 1 if digit == p - 1 else 2
            assert 2**max(0, b - supply(n, p)) <= weight
            total_weight += weight
            digit_checks += 1
        assert total_weight == (2*p - 1)**b

    window_checks = 0
    for p, width, a in ((2, 1, 3), (2, 2, 2), (3, 1, 1)):
        cutoff = p**((2*p - 1)*(width + 1)*a)
        failures = sum(
            supply(n, p) < sum(valuation(n - i, p) for i in range(width))
            for n in range(width, cutoff)
        )
        assert 2**a * failures <= (width + 1)*cutoff
        window_checks += cutoff - width
    print(f"{digit_checks:,} weighted digit comparisons and {window_checks:,} window counts")


if __name__ == "__main__":
    check_small()
    check_large_primes()
    check_power_bounds()
