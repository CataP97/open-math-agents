"""Check the residue search and two-adic formulas against exact arithmetic."""

from math import comb, prod

from residue_weights import least_at_weight, powers_of_two, shortest_positive_weights


def test_weights():
    cases = 0
    for modulus in range(1, 130, 2):
        period = len(powers_of_two(modulus))
        steps = {pow(2, exponent, modulus) for exponent in range(period)}
        seen = [None] * modulus
        layer = {0}
        for depth in range(1, modulus + 1):
            layer = {(start + step) % modulus for start in layer for step in steps}
            for residue in layer:
                if seen[residue] is None:
                    seen[residue] = depth
            if all(distance is not None for distance in seen):
                break
        assert seen == shortest_positive_weights(modulus)

        for residue, first in enumerate(seen):
            for count in range(max(1, first - 1), first + 5):
                number = least_at_weight(modulus, residue, count)
                if count < first:
                    assert number is None
                else:
                    assert number % modulus == residue
                    assert number.bit_count() == count and number < 1 << (period * count)
                cases += 1

    for modulus in range(1, 28, 2):
        brute = {}
        for n in range(1 << 16):
            brute.setdefault((n % modulus, n.bit_count()), n)
        for (residue, count), n in brute.items():
            assert least_at_weight(modulus, residue, count) == n
            cases += 1
    return cases


def valuation_two(n):
    return (n & -n).bit_length() - 1


def test_windows():
    cases = 0
    for n in range(1, 385):
        assert valuation_two(comb(2 * n, n)) == n.bit_count()
        for suffix in range(1, 9):
            base = 1 << suffix
            high, low = divmod(n, base)
            for width in range(1, min(base, n, 24) + 1):
                exact = valuation_two(prod(range(n - width + 1, n + 1)))
                if low >= width:
                    expected = valuation_two(prod(range(low - width + 1, low + 1)))
                else:
                    before = valuation_two(prod(range(1, low + 1)))
                    after = valuation_two(prod(range(base + low + 1 - width, base)))
                    expected = before + suffix + valuation_two(high) + after
                assert exact == expected
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"Residue and least-value comparisons: {test_weights():,}")
    print(f"Descending-window valuation comparisons: {test_windows():,}")
