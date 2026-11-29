"""Check the prime-power shift and window demand with independent valuations."""
import json
from math import comb, prod
from random import Random


def vp(n, p):
    assert n > 0
    units = 0
    while n % p == 0:
        units += 1
        n //= p
    return units


def factorial_valuation(n, p):
    result = 0
    while n:
        n //= p
        result += n
    return result


def central_valuation(n, p):
    return factorial_valuation(2*n, p) - 2*factorial_valuation(n, p)


def trials():
    rng = Random(396)
    checked = strict = shared = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        power = p
        while power <= 1500:
            for multiplier in (1, 2, 3, p+1, 2*p-1):
                x = multiplier * power
                offsets = {(0, 0), (0, power-1), (power-1, 0),
                           (power//2, power-1-power//2)}
                for _ in range(20):
                    i = rng.randrange(power)
                    offsets.add((i, rng.randrange(power-i)))
                for i, j in offsets:
                    n = x + i
                    from_parts = vp(x, p) + factorial_valuation(i, p) + factorial_valuation(j, p)
                    from_window = vp(prod(range(x-j, n+1)), p)
                    assert from_parts == from_window
                    old = central_valuation(x, p)
                    extra = central_valuation(i, p)
                    new = central_valuation(n, p)
                    assert old + extra <= new
                    if n < 50:
                        assert new == vp(comb(2*n, n), p)
                    checked += 1
                    strict += extra > 0
                    shared += from_parts > vp(x, p)
            power *= p
    return checked, strict, shared


checked, extra, shared = trials()
assert vp(comb(24, 12), 2) == 2
assert vp(comb(2, 1), 2) == 1
assert vp(prod(range(10, 14)), 2) == vp(comb(26, 13), 2) == 3
print(json.dumps({"cases": checked, "positive_shift_carries": extra,
                  "shared_prime_cases": shared, "example":
                  {"prime": 2, "anchor": 12, "endpoint": 13, "window": [10, 11, 12, 13],
                   "anchor_carries": 2, "shift_carries": 1, "window_demand": 3}}, indent=2))
