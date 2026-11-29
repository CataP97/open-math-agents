"""Replay the finite state rule and the cleared balance on short prime chains."""
from itertools import product
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def chain_at(bottom, jumps):
    result = [bottom]
    for exponent in jumps:
        result.append((1 << exponent) * result[-1] - 1)
    return result


def dyadic_order(n):
    return (n & -n).bit_length() - 1


def check_integer_states():
    checked = 0
    for bound in range(1, 129):
        for state in range(1, bound + 1):
            exponents = [e for e in range(1, 12) if bound < (1 << e) * state <= 2 * bound]
            assert len(exponents) == 1
            following = (1 << exponents[0]) * state - bound
            assert 1 <= following <= bound
            checked += 1
    return checked


def check_balance(values, jumps, a):
    scales = [0]
    for jump in jumps:
        scales.append(scales[-1] + jump)
    u = scales[-1]
    B = (values[0] + 1) * (1 << u) * ((1 << a) + 1)
    C = values[-1] * (1 << a)
    divisor = gcd(B, C)
    B, C = B // divisor, C // divisor
    if B % 2:
        B, C = 2 * B, 2 * C
    A = C * (values[0] + 1)
    assert B % 4 == 2 and C < B
    assert B * values[-1] * (1 << a) == A * (1 << u) * ((1 << a) + 1)
    states = [B * value - A * (1 << power) for value, power in zip(values, scales)]
    assert all(s > 0 for s in states)
    assert states[-1] * (1 << (a - u)) == A
    for j, jump in enumerate(jumps):
        assert states[j + 1] + B == (1 << jump) * states[j]
    padding = 0
    while B * 31**padding < A:
        padding += 1
    for j, state in enumerate(states):
        if j + padding <= len(jumps):
            assert 1 <= state <= B
    if (1 << a) >= 2 * C:
        assert values[0] <= 4 * B
    return padding


if __name__ == "__main__":
    checked = 0
    sample = None
    for bottom in range(3, 80, 2):
        if not prime(bottom):
            continue
        for depth in (1, 2, 3):
            for jumps in product(range(5, 9), repeat=depth):
                values = chain_at(bottom, jumps)
                if not all(prime(value) for value in values[1:]):
                    continue
                minimum_a = sum(jumps) + dyadic_order(bottom + 1) - 1
                for extra in (0, 2, 6, 12):
                    padding = check_balance(values, jumps, minimum_a + extra)
                    checked += 1
                    if depth == 3 and len(set(jumps)) > 1 and padding < 3:
                        sample = (values, jumps, padding)
    assert sample is not None
    print(f"Checked {check_integer_states()} deterministic states and {checked} exact cleared balances.")
    print(f"Variable-jump example {sample[0]} with edge exponents {sample[1]} and padding {sample[2]}.")
