"""Compare the Pascal determinant with the six-point conic determinant."""
from itertools import permutations

ZERO = (0,) * 12


def monomial(i):
    powers = tuple(int(j == i) for j in range(12))
    return {powers: 1}


def add(p, q):
    result = p.copy()
    for key, coefficient in q.items():
        total = result.get(key, 0) + coefficient
        if total:
            result[key] = total
        else:
            result.pop(key, None)
    return result


def neg(p):
    return {key: -coefficient for key, coefficient in p.items()}


def mul(p, q):
    result = {}
    for left, a in p.items():
        for right, b in q.items():
            key = tuple(i+j for i, j in zip(left, right))
            result[key] = result.get(key, 0) + a*b
    return {key: coefficient for key, coefficient in result.items() if coefficient}


def cross(a, b):
    return tuple(
        add(mul(a[i], b[j]), neg(mul(a[j], b[i])))
        for i, j in ((1, 2), (2, 0), (0, 1))
    )


def det(a, b, c):
    result = {}
    for x, y in zip(cross(a, b), c):
        result = add(result, mul(x, y))
    return result


def main():
    a, b, c, d, e, f = [(monomial(2*i), monomial(2*i+1), {ZERO: 1}) for i in range(6)]
    pascal = det(cross(cross(a, b), cross(d, e)),
                 cross(cross(b, c), cross(e, f)),
                 cross(cross(c, d), cross(f, a)))
    terms = ((0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (0, 2))
    conic = {}
    for order in permutations(range(6)):
        inv = sum(order[i] > order[j] for i in range(6) for j in range(i+1, 6))
        conic[sum((terms[i] for i in order), ())] = (-1)**inv
    assert pascal == conic or pascal == neg(conic)
    sign = 1 if pascal == conic else -1
    print(f"Pascal expansion equals {sign:+d} times the conic determinant, with {len(pascal)} terms")
    assert sign == 1 and len(pascal) == 720
    for degree in range(3, 12):
        assert len({dx + degree * dy for dx, dy in terms}) == len(terms)
    assert len({2 * dx + 3 * dy for dx, dy in terms}) == len(terms)


if __name__ == "__main__":
    main()
