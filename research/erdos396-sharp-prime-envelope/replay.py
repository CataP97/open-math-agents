"""Check the extremal formulas independently with factorial floor sums."""
from math import comb, prod
import json


PRIMES = (2, 3, 5, 7, 11, 13, 17, 19)


def factorial_valuation(n, prime):
    value = 0
    while n >= prime:
        n //= prime
        value += n
    return value


def valuation(n, prime):
    assert n > 0
    value = 0
    while n % prime == 0:
        n //= prime
        value += 1
    return value


def central(n, prime):
    return factorial_valuation(2*n, prime) - 2*factorial_valuation(n, prime)


def paid(n, width, prime):
    return n >= width and (
        factorial_valuation(n, prime) - factorial_valuation(n-width, prime)
        <= central(n, prime)
    )


def odd_candidate(prime, width, places):
    return sum(
        prime**j * max((width // prime**j) % prime, prime//2 + (j == 0))
        for j in range(places)
    )


def replay():
    central_tests = maxima = feasibility = endpoints = complete_searches = 0
    for prime in PRIMES:
        first = {}
        for n in range(1_001):
            supply = central(n, prime)
            for m in range(supply+1):
                if n > 0 or prime == 2:
                    first.setdefault(m, n)
            if n <= 128:
                assert supply == valuation(comb(2*n, n), prime)
                width = min((n*7) % 19, n)
                actual = prod(range(n-width+1, n+1))
                assert paid(n, width, prime) == (valuation(actual, prime) <= supply)
                central_tests += 1
        for m, n in first.items():
            expected = 2**m-1 if prime == 2 else (prime**m+1)//2
            assert n == expected
            maxima += 1

        for m in range(12):
            stop = prime**m
            if stop > 3_000:
                break
            for width in range(min(stop+2, 45)):
                predicted = width < stop and factorial_valuation(width, prime) <= m
                assert any(paid(n, width, prime) for n in range(width, stop)) == predicted
                if predicted:
                    assert paid(stop-1, width, prime)
                feasibility += 1

        for width in range(81):
            m = factorial_valuation(width, prime)
            if prime == 2:
                first_paid = max(width, 2**m-1)
            elif width < prime:
                first_paid = width
            elif width < 2 * prime:
                first_paid = max(width, prime + (prime + 1) // 2)
            else:
                assert width < prime**m
                first_paid = odd_candidate(prime, width, m)
            assert paid(first_paid, width, prime)
            endpoints += 1
            if first_paid <= 20_000:
                assert not any(paid(n, width, prime) for n in range(width, first_paid))
                complete_searches += 1

    examples = [
        {"prime": p, "width": k, "endpoint": odd_candidate(p, k, factorial_valuation(k, p))}
        for p, k in ((3, 8), (3, 15), (5, 20), (7, 35))
    ]
    return {"direct_valuations": central_tests, "maxima": maxima,
            "local_feasibility_tests": feasibility, "candidate_endpoints": endpoints,
            "exhaustive_minima": complete_searches, "examples": examples}


if __name__ == "__main__":
    print(json.dumps(replay(), indent=2, sort_keys=True))
