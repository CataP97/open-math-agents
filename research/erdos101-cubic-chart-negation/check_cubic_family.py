"""Verify the dense cubic input family using exact integer arithmetic."""


def verify(max_size):
    checked = 0
    for m in range(1, max_size+1):
        points = {(x, x**3) for x in range(-3*m, 2*m+1)}
        lines = set()
        for i in range(1, m+1):
            for j in range(m+1, 2*m+1):
                k = -i-j
                assert i < j and k < 0
                a, b, c = (i, i**3), (j, j**3), (k, k**3)
                assert {a, b, c} <= points
                # The cross product tests collinearity without using the cubic factorization.
                assert (b[0]-a[0])*(c[1]-a[1]) == (c[0]-a[0])*(b[1]-a[1])
                slope, remainder = divmod(b[1]-a[1], b[0]-a[0])
                assert remainder == 0
                lines.add((slope, a[1]-slope*a[0]))
                checked += 1
        assert len(points) == 5*m+1 <= 6*m
        assert 36*len(lines) == (6*m)**2
    return checked


if __name__ == "__main__":
    print(f"Cubic triples independently checked: {verify(64):,}")
