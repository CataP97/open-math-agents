"""Check prime-power deficit windows against independent factorial valuations."""
from collections import Counter
import json
from math import comb, prod

from factor_tools import carry_count, v_factorial
from scan import primes_through


def replay():
    counts = Counter()
    for p in primes_through(47):
        for multiplier in range(1, 97):
            x = p * multiplier
            carries = [carry_count(p, n) for n in range(x, x + p)]
            measured = [v_factorial(p, 2*n) - 2*v_factorial(p, n) for n in range(x, x + p)]
            assert carries == measured == sorted(measured)
            counts["short intervals tested"] += 1
            counts["endpoints and factorial valuations"] += p
            e, part = 0, x
            while part % p == 0:
                e, part = e + 1, part // p
            for width in sorted({0, p // 2, p - 1}):
                if carries[width] >= e:
                    continue
                assert all(val < e for val in carries[:width + 1])
                counts["certified deficit intervals"] += 1
                if carries[width] > 0:
                    counts["certified intervals with positive terminal carry"] += 1
    assert carry_count(5, 29) == 1
    for n in range(25, 30):
        assert prod(range(n - 4, n + 1)) % 25 == 0 and comb(2*n, n) % 25 != 0
    print(json.dumps(dict(counts), sort_keys=True, indent=2))


if __name__ == "__main__":
    replay()
