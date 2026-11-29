"""Replay the marked-pencils arithmetic with exact rational numbers."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def expected_weight(k, i, marked, unmarked):
    rates = [marked] * i + [unmarked] * (k - i)
    weight = Q(0)
    for retained in product((False, True), repeat=k):
        count = sum(retained)
        if count in (2, 4):
            sign = 1 if count == 2 else -1
            weight += sign * prod(
                rate if keep else 1 - rate for rate, keep in zip(rates, retained)
            )
    return weight


def prices(p):
    denominator = 3 * p**2 + 14 * p - 3
    return denominator, denominator - 4 * p, 3 * p, 3 * p**2


def polynomial(x):
    return 99 * x**3 - 192 * x**2 + 125 * x - 27


def table(x):
    return x * (2 - 3 * x) / 6, x * (3 * x - 1) / 9, x**2 - 4 * x / 3 + Q(1, 2)


def main():
    classes = [(k, i) for k in (2, 3, 4) for i in range(k + 1)]
    retentions = sorted({Q(i, n) for n in range(1, 33) for i in range(n + 1)})
    fixed_weight = [9 * expected_weight(k, i, Q(1), Q(2, 3)) for k, i in classes]
    assert fixed_weight == [4, 6, 9, 4, 4, 3, 0, Q(8, 9), Q(-2, 3), -3, -6, -9]
    assert prices(Q(2, 3)) == (Q(23, 3), Q(5), Q(2), Q(4, 3))
    assert Q(4983, 14950) < Q(1, 3)
    assert polynomial(Q(519399, 10**6)) < 0 < polynomial(Q(2597, 5000))

    certificate_tests = 0
    for p in (r for r in retentions if Q(2, 3) <= r):
        D, alpha, beta, gamma = prices(p)
        for k, i in classes:
            slack = alpha * comb(i, 2) + beta * i * (k - i) + gamma * comb(k - i, 2)
            slack -= D * (i if k == 4 else 0) + 3 * expected_weight(k, i, Q(1), p)
            formulas = {
                2: [0, 0, 3 * p**2 + 10 * p - 6],
                3: [9 * p**3, 9 * p**2, 3 * p**2 + 19 * p - 6, 3 * alpha],
                4: [3 * p**3 * (12 - 5 * p),
                    18 * (p - Q(7, 18))**2 + Q(5, 18) + 6 * p**2 * (1 - p),
                    0, 0, 6 * p**2 + 4 * p - 3],
            }
            assert slack == formulas[k][i] >= 0
            certificate_tests += 1

    density_tests = 0
    for x in sorted(set(retentions) | {Q(27, 52), Q(13, 25), Q(8, 15)}):
        a, b, c = table(x)
        assert (a + 3 * b, 4 * a + 3 * b, a + c, 2 * a + 3 * b) == (
            x**2 / 2, x * (1 - x), (1 - x)**2 / 2, x / 3
        )
        assert 4 * a * c - (2 * a + b)**2 == -2 * x * polynomial(x) / 81
        if Q(1, 2) <= x <= Q(8, 15):
            p = (2 * a + b) / (2 * c)
            assert Q(2, 3) <= p <= 1
            D, alpha, beta, gamma = prices(p)
            budget = alpha * x**2 / 2 + beta * x * (1 - x) + gamma * (1 - x)**2 / 2
            assert budget == D * x / 3 + 3 * (a - (2 * a + b) * p + c * p**2)
            assert (budget <= D * x / 3) == (0 <= polynomial(x))
        density_tests += 1

    for m, u in product(range(31), repeat=2):
        assert 4983 * (m + u) * m - 325 * (15 * m*m + 12 * m*u + 4 * u*u) == (
            (12 * m - 13 * u) * (9 * m + 100 * u)
        )

    bias_tests = 0
    biases = [Q(j, 24) for j in range(25)]
    sample_weights = [
        tuple(expected_weight(k, i, s, p) for k, i in ((4, 2), (4, 3), (2, 0)))
        for s, p in product(biases, repeat=2)
    ]
    for x in sorted(set(retentions) | {Q(27, 52)}):
        if x < Q(1, 3) or polynomial(x) > 0:
            continue
        counts = table(x)
        for weights in sample_weights:
            assert sum(a * b for a, b in zip(counts, weights)) >= 0
            bias_tests += 1

    assert table(Q(27, 52)) == tuple(Q(t, 5408) for t in (207, 174, 418))
    print(f"Verified {certificate_tests} class slacks and {density_tests} pair/discriminant checks")
    print(f"Verified 961 cutoff factors and {bias_tests} two-rate sampling checks")


if __name__ == "__main__":
    main()
