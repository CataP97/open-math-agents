"""Cross-check the finite packing thresholds by independent integer enumeration."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt
import json


def progressions(k, n):
    for difference in range(1, (n - 1) // (k - 1) + 1):
        for first in range(1, n - (k - 1)*difference + 1):
            yield tuple(first + i*difference for i in range(k))


def exact(k, n):
    masks = tuple(sum(1 << (x - 1) for x in line) for line in progressions(k, n))

    @cache
    def transversal(available):
        if not available:
            return 0
        first = available[0]
        return 1 + min(
            transversal(tuple(line for line in available if not line & choice))
            for i in range(n) if first & (choice := 1 << i)
        )

    return n - transversal(masks)


def prime(k):
    return k > 1 and all(k % d for d in range(2, isqrt(k) + 1))


def replay():
    checks = Counter()
    for k in range(2, 10):
        for n in range(19):
            result = exact(k, n)
            assert result <= n - n // k
            if prime(k) and n <= k*(k - 1):
                assert result == n - n // k
            if n == k*(k - 1) + 1 and prime(k):
                assert result == n - k
            if n and n % k == 1 and n // k >= k - 1:
                assert result <= n - n // k - 1
            checks['exhaustive optimal transversals'] += 1
    for k in range(2, 32):
        if not prime(k):
            continue
        n = k*(k - 1)
        for line in progressions(k, n):
            assert any(x % k == 0 for x in line)
            checks['prime-range progressions'] += 1
        for line in progressions(k, n + 1):
            assert any(x % k == 1 for x in line)
            checks['prime-boundary progressions'] += 1
        assert sum(x % k == 0 for x in range(1, n + 1)) == k - 1
        assert sum(x % k == 1 for x in range(1, n + 2)) == k
        checks['prime lengths'] += 1
    for k in range(2, 65):
        for t in range(k - 1, k + 5):
            n = t*k + 1
            for j in range(k):
                x = j*k + 1
                blocks = [
                    *[(b*k + 1, (b+1)*k) for b in range(j)],
                    *[(x + b*k + 1, x + (b+1)*k) for b in range(t - j)],
                ]
                assert len(blocks) == t
                assert all(1 <= lo <= hi <= n and hi - lo + 1 == k and not lo <= x <= hi
                           for lo, hi in blocks)
                assert all(hi < lo_next for (_, hi), (lo_next, _) in zip(blocks, blocks[1:]))
                checks['distinct omission configurations'] += 1
    for k in range(2, 15):
        for t in range(6):
            for s in range(1, 6):
                n = t*k + s
                for rows in combinations_with_replacement(range(t + 1), s):
                    holes = tuple(row*k + i for i, row in enumerate(rows, 1))
                    assert tuple(sorted(set(holes))) == holes
                    remaining = []
                    for a, b in zip((0, *holes), (*holes, n + 1)):
                        assert (b - a - 1) % k == 0
                        remaining.extend(
                            tuple(range(first, first + k)) for first in range(a + 1, b, k)
                        )
                    assert len(remaining) == t
                    assert sorted((*holes, *(x for block in remaining for x in block))) == list(range(1, n + 1))
                    checks['ordered column configurations'] += 1
    print(json.dumps(dict(checks), sort_keys=True, indent=2))


if __name__ == '__main__':
    replay()
