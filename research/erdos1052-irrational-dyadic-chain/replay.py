"""Replay the finite affine block obstruction and deterministic tail states."""

from itertools import product
import json
from math import isqrt


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def apply_block(value, exponents, modulus=None):
    for exponent in exponents:
        value = (value << exponent) - 1
        if modulus is not None:
            value %= modulus
    return value


def main():
    block_trials = 0
    maximum_return = 0
    for q in range(3, 98, 2):
        if not is_prime(q):
            continue
        for length in range(1, 5):
            for exponents in product((1, 2, 3), repeat=length):
                values = {apply_block(x, exponents, q) for x in range(q)}
                assert len(values) == q
                x = 0
                for period in range(1, q + 1):
                    x = apply_block(x, exponents, q)
                    if x == 0:
                        break
                assert x == 0
                full = apply_block(q, exponents * period)
                assert full > q and full % q == 0
                block_trials += 1
                maximum_return = max(maximum_return, period)

    transition_checks = 0
    state_orbits = 0
    maximum_state_period = 0
    for B in range(1, 129):
        transition = {}
        for state in range(1, B + 1):
            power = 1
            while (state << power) <= B:
                power += 1
            assert B < state << power <= 2 * B
            assert (state << (power - 1)) <= B
            transition[state] = (state << power) - B
            transition_checks += 1
        for start in transition:
            state, seen = start, {}
            while state not in seen:
                seen[state] = len(seen)
                state = transition[state]
            period = len(seen) - seen[state]
            assert 1 <= period <= len(seen) <= B
            maximum_state_period = max(maximum_state_period, period)
            state_orbits += 1
    print(json.dumps({
        "modular_block_trials": block_trials,
        "largest_block_return": maximum_return,
        "integer_tail_transitions": transition_checks,
        "integer_tail_orbits": state_orbits,
        "largest_tail_period": maximum_state_period,
    }))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the exact replay")
    main()
