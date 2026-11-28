"""Check the reversed quartic recurrences by factorial floor sums."""

from math import isqrt


def primes_through(bound):
    is_prime = [True] * (bound + 1)
    is_prime[0] = is_prime[1] = False
    for prime in range(2, isqrt(bound) + 1):
        if is_prime[prime]:
            for multiple in range(prime * prime, bound + 1, prime):
                is_prime[multiple] = False
    return [prime for prime in range(2, bound + 1) if is_prime[prime]]


def distinct_prime_factors(value, primes):
    for prime in primes:
        if prime * prime > value:
            break
        if value % prime == 0:
            yield prime
            while value % prime == 0:
                value //= prime
    if value > 1:
        yield value


def binomial_valuation(n, p):
    valuation = 0
    power = p
    while power <= 2 * n:
        valuation += 2 * n // power - 2 * (n // power)
        power *= p
    return valuation


def main():
    upper = 5001
    primes = primes_through(upper)
    recurrences = obstructions = beyond_cutoff = 0
    first_beyond_cutoff = None
    for t in range(11, upper + 1, 2):
        u = t * t - 69
        n = (u * u - 16) // 128
        shifts = (3, 7, 11) if t * t % 16 == 1 else (1, 5, 9)
        for d in shifts:
            i = (d * d - 1) // 8
            a, b = (u - 4 * d) // 16, (u + 4 * d) // 8
            assert b == 2 * a + d and b % 2 == 1 and n == a * b + i

            for divisor, is_smaller in ((a, True), (b, False)):
                for p in distinct_prime_factors(divisor, primes):
                    if p <= 2 * i or p * p <= d * b:
                        continue
                    k = divisor // p
                    high = 2 * k * k if is_smaller else (k * k - 1) // 2
                    actual = binomial_valuation(n, p)
                    assert actual == binomial_valuation(high, p), (t, i, p)
                    recurrences += 1

                    if p > 34 and p * p > 2 * t * t and 64 * p**3 > t**4:
                        assert actual == 0 and (n - i) % (p * p) != 0, (t, i, p)
                        obstructions += 1
                        if p * (p + 1) <= 2 * (n - i):
                            beyond_cutoff += 1
                            if first_beyond_cutoff is None:
                                first_beyond_cutoff = t, i, p, n

    print("reversed recurrences:", recurrences)
    print("large-prime obstructions:", obstructions)
    print("obstructions beyond the general cutoff:", beyond_cutoff)
    print("first such (t, i, p, n):", first_beyond_cutoff)


if __name__ == "__main__":
    main()
