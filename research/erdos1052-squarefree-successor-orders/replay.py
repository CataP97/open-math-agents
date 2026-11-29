"""Check exact cyclotomic layer values and orders on small squarefree cases."""
from functools import cache
from math import gcd, isqrt, prod


def divisors(n):
    low, high = [], []
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            low.append(d)
            if d * d != n:
                high.append(n // d)
    return low + high[::-1]


def factor(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


@cache
def cyclotomic_at(base, index):
    denominator = prod(cyclotomic_at(base, j) for j in divisors(index) if j < index)
    quotient, remainder = divmod(base**index - 1, denominator)
    assert remainder == 0
    return quotient


def order(base, p):
    value = p - 1
    for q in factor(value):
        while value % q == 0 and pow(base, value // q, p) == 1:
            value //= q
    return value


def check_case(base, exponent):
    value = base**exponent + 1
    layers = [d for d in divisors(2 * exponent) if exponent % d]
    assert prod(cyclotomic_at(base, d) for d in layers) == value
    factors = factor(value)
    if any(e != 1 for e in factors.values()):
        return 0, 0
    odd_exponent = exponent
    power = 2
    while odd_exponent % 2 == 0:
        odd_exponent //= 2
        power *= 2
    assert layers == [power * d for d in divisors(odd_exponent)]
    if base % 4 == 1:
        assert gcd(value // 2, exponent) == 1
    seen = set()
    for p in factors:
        if p == 2:
            continue
        assert exponent % p != 0
        hits = [d for d in layers if cyclotomic_at(base, d) % p == 0]
        assert hits == [order(base, p)]
        assert (p - 1) % hits[0] == 0
        seen.update(hits)
    assert seen == set(layers)
    assert 2 ** len(factor(odd_exponent)) <= len(divisors(odd_exponent))
    return 1, sum(p != 2 for p in factors)


if __name__ == "__main__":
    inputs = [(b, e) for b in (3, 5, 7, 9, 13, 17) for e in range(1, 9)]
    inputs += [(65537, 1), (65537, 2)]
    cases, primes = map(sum, zip(*(check_case(b, e) for b, e in inputs)))
    assert 9**5 + 1 == 5**2 * 2362
    assert sum(factor(1 + p).get(2, 0) for p in (3, 5, 7, 19, 31, 223, 607)) == 23
    print(f"Checked {len(inputs)} cyclotomic products and {primes} odd-prime order assignments in {cases} squarefree cases.")
    print("Checked the exponent-sharing square obstruction and the 23-unit small-prime ledger.")
