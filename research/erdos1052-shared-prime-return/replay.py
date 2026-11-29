"""Exact replay for affine return budgets and the two known examples."""
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def exact_return(parts, p, chain):
    """Verify the completed number, the unary edges, and the full p-ledger."""
    number = prod(q**e for q, e in parts.items())
    assert prod(q**e + 1 for q, e in parts.items()) == 2 * number
    assert valuation(2**parts[2] + 1, p) == 1
    assert all(parts[q] == 1 for q in chain)
    f = valuation(chain[-1] + 1, p)
    nodes = [p**parts[p], *chain, p**f]
    gain, remainder = 1, 0
    for x, y in zip(nodes, nodes[1:]):
        edge = valuation(x + 1, 2)
        assert edge > 0 and x + 1 == 2**edge * y
        remainder += gain
        gain *= 2**edge
    assert 0 < remainder < gain and nodes[0] + remainder == gain * nodes[-1]
    other = sum(valuation(q**e + 1, p) for q, e in parts.items() if q not in (2, chain[-1]))
    assert parts[p] == 1 + f + other
    return number, f, other


visited = feasible = equalities = 0
for p in range(3, 100, 2):
    if not prime(p):
        continue
    is_seed = any(pow(2, a, p) == p - 1 for a in range(1, p))
    for d in range(2, 15):
        for f in range(1, d + 1):
            for u in range(2, (p**d + 1).bit_length() + 2):
                gain = 2**u
                remainder = gain * p**f - p**d
                visited += 1
                if not 0 < remainder < gain:
                    continue
                feasible += 1
                assert 2*f <= d
                if 2*f == d:
                    equalities += 1
                    assert gain == p**f + 1
                    if is_seed:
                        assert (p, d, f, u, remainder) == (3, 2, 1, 2, 3)

sample = {2: 1, 3: 2, 5: 1}
wall = {2: 18, 3: 1, 5: 4, **{q: 1 for q in (7, 11, 13, 19, 37, 79, 109, 157, 313)}}
assert exact_return(sample, 3, [5]) == (90, 1, 0)
assert exact_return(wall, 5, [313, 157, 79]) == (146361946186458562560000, 1, 2)
print(f"Checked {visited} affine candidates, {feasible} positive remainders and {equalities} equalities.")
print("Full unitary balance verified for 90 and Wall's number; (return, other) = (1, 0) and (1, 2).")
