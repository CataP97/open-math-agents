"""Check the exact short-arc estimate and the even counterexample family."""

from math import gcd


def check_mixed_arcs():
    mixed_arcs = 0
    for modulus in range(7, 101):
        for step in range(1, modulus):
            order = modulus // gcd(step, modulus)
            for start in range(modulus):
                values = [(start + index * step) % modulus
                          for index in range(min(16, order))]
                differences = [y - x for x, y in zip(values, values[1:])]
                for length in range(3, len(values) + 1):
                    arc = values[:length]
                    spread = max(arc) - min(arc)
                    if 3 * spread >= 2 * modulus:
                        continue
                    used_steps = differences[:length - 1]
                    if min(used_steps) == max(used_steps):
                        continue

                    larger_step = max(step, modulus - step)
                    pairs = (length - 1) // 2
                    lower = larger_step + (pairs - 1) * (2 * larger_step - modulus)
                    assert spread >= lower
                    if modulus % 2 == 0:
                        assert spread >= modulus // 2 + 2 * pairs - 1
                    mixed_arcs += 1
    return mixed_arcs


def check_sharp_examples():
    cases = 0
    for length in range(3, 101):
        for half_modulus in range(3 * length, 3 * length + 120):
            modulus = 2 * half_modulus
            values = [2 * (index // 2) + (half_modulus if index % 2 == 0 else 1)
                      for index in range(length)]
            ordered = sorted(values)
            assert len(set(values)) == length
            assert min(values) == 1
            assert max(values) == half_modulus + 2 * ((length - 1) // 2)
            assert all((value - values[0] - index * (half_modulus + 1)) % modulus == 0
                       for index, value in enumerate(values))
            assert len({y - x for x, y in zip(ordered, ordered[1:])}) > 1
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"Wrapping arc checks: {check_mixed_arcs():,}")
    print(f"Sharp even examples: {check_sharp_examples():,}")
