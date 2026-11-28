from collections import Counter


def balance_histogram(prime, width, limit, depth, require_full_window):
    """Count residues by net valuation supply across the given low digits."""
    states = {(False, True, False, 0): 1}
    power = 1
    for _ in range(depth):
        width_digit = (width // power) % prime
        limit_digit = (limit // power) % prime
        power *= prime
        floor_demand = width // power
        updated = Counter()
        for (below_width, at_most_limit, carry, balance), count in states.items():
            for digit in range(prime):
                next_below_width = digit < width_digit or (digit == width_digit and below_width)
                next_at_most_limit = digit < limit_digit or (digit == limit_digit and at_most_limit)
                next_carry = 2 * digit + carry >= prime
                next_balance = balance + next_carry - floor_demand - next_below_width
                next_state = (next_below_width, next_at_most_limit, next_carry, next_balance)
                updated[next_state] += count
        states = updated

    distribution = Counter()
    for (below_width, at_most_limit, _, balance), count in states.items():
        if at_most_limit and (not require_full_window or not below_width):
            distribution[balance] += count
    return distribution


def valuation(prime, n):
    result = 0
    while n:
        n //= prime
        result += n
    return result


def exact_balance(prime, width, n):
    return valuation(prime, 2 * n) - 3 * valuation(prime, n) + valuation(prime, n - width)


def digit_depth(prime, upper):
    power = 1
    depth = 0
    while power <= 2 * upper:
        power *= prime
        depth += 1
    return depth


def test():
    for prime in (2, 3, 5, 7, 11):
        for width in (1, 4, 17, 18, 23):
            for upper in (width, width + 97, 233, 1024):
                expected = Counter(
                    exact_balance(prime, width, n) for n in range(width, upper + 1)
                )
                actual = balance_histogram(prime, width, upper, digit_depth(prime, upper), True)
                assert actual == expected, (prime, width, upper)
    for prime in (2, 3, 5, 7):
        for depth in (2, 3, 4):
            for width in (1, 4, 17, 18):
                period = prime ** depth
                expected = Counter()
                for residue in range(period):
                    balance = 0
                    for index in range(1, depth + 1):
                        power = prime ** index
                        remainder = residue % power
                        balance += (2 * remainder >= power) - width // power - (remainder < width % power)
                    expected[balance] += 1
                assert balance_histogram(prime, width, period - 1, depth, False) == expected
    assert all(exact_balance(p, 17, 20021368432952099) >= 0 for p in (2, 3, 5, 7, 11, 13))
    assert exact_balance(39679, 18, 20021368432952099) < 0


if __name__ == "__main__":
    test()
    width = 18
    upper = 10 ** 17
    print("Independent enumeration cross-checks passed")
    print(f"Exact prime tests, {width} <= n <= {upper}:")
    for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        distribution = balance_histogram(prime, width, upper, digit_depth(prime, upper), True)
        assert sum(distribution.values()) == upper - width + 1
        pass_count = sum(count for balance, count in distribution.items() if balance >= 0)
        print(f"p={prime:2}: {pass_count} of {sum(distribution.values())} pass")

    prime = 2
    cutoff = digit_depth(prime, upper)
    print("Low digit exclusions using at most b-t-1 additional carries:")
    for depth in (24, 40, 48, 52, 56):
        period = prime ** depth
        budget = cutoff - depth - 1
        distribution = balance_histogram(prime, width, period - 1, depth, False)
        excluded = sum(count for balance, count in distribution.items() if balance < -budget)
        offset_classes = 0
        for i in range(width):
            base_demand = valuation(prime, i) + valuation(prime, width - 1 - i)
            low_carries = valuation(prime, 2 * i) - 2 * valuation(prime, i)
            for s in range(1, depth + 1):
                if s + base_demand > low_carries + cutoff - s - 1:
                    assert prime ** s >= width
                    offset_classes += prime ** (depth - s)
                    break
        print(f"t={depth:2}: excludes {excluded} of {period} residue classes, offset factorial bound {offset_classes}")
