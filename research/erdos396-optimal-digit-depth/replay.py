"""Replay exact floor costs at ordinary and near-cutoff ranges."""
from math import isqrt


def floor_log(p, t):
    result = 0
    while p <= t:
        t //= p
        result += 1
    return result


def cost(t, p, depth):
    return (t // p ** (depth + 1) + 1) * ((p + 1) // 2) ** depth


def preferred_depth(t, p):
    r = floor_log(p, t)
    return min((max(r - 1, 0), r), key=lambda depth: cost(t, p, depth))


def check(t, p):
    r = floor_log(p, t)
    chosen = preferred_depth(t, p)
    optimal = cost(t, p, chosen)
    values = [cost(t, p, d) for d in range(r + 8)]
    assert optimal == min(values)
    assert cost(t, p, max(r - 1, 0)) <= 2 * optimal
    if t < p * p:
        assert optimal == min(t // p + 1, (p + 1) // 2)
    if p % 2 and 2 * t < p * p:
        assert optimal == t // p + 1
    return chosen, optimal


def main():
    checks = sum(bool(check(t, p)) for p in range(2, 83) for t in range(4097))
    boundary_checks = 0
    for p in (2, 3, 5, 17, 97, 509, 1009):
        for power in range(1, 17):
            value = p ** power
            for t in (value - 1, value, value + 1, (p - 1) * value):
                check(t, p)
                boundary_checks += 1
    p = 1009
    t = p * (p - 1)
    depth, optimal = check(t, p)
    assert (depth, cost(t, p, 0), optimal) == (1, p, (p + 1) // 2)

    k, b, m, t, y = 3, 29, 30, 100_000, 5000
    band = [p for p in range(b + 1, y + 1) if all(p % q for q in range(2, isqrt(p) + 1))]
    wide = [p for p in band if 2 * t < p * p]
    square = (k + 1) * (t // b + isqrt(m * t) + 1)
    loss = (k + 1) * sum(cost(t, p, preferred_depth(t, p)) for p in band)
    mandatory = (k + 1) * sum(t // p + 1 for p in wide)
    assert mandatory <= loss
    assert square + mandatory >= t
    print(f"{checks} finite minima and {boundary_checks} logarithmic boundary cases.")
    print(f"Near factor-two saving at p=1009: depth zero {p}, optimum {optimal}.")
    print(f"Width four sample: square loss {square}, mandatory wide-band loss {mandatory}, range {t}.")


if __name__ == "__main__":
    main()
