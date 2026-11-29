"""Check the partial Pocklington certificates and successor paths with exact integers."""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent

CASES = [
    (269, [[424255915796187428893811], [67]], 17),
    (353, [[3803909572078746837295094051706948091], [67]], 17),
    (409, [[18791937710720575305760721588966789412396307, 29],
           [18791937710720575305760721588966789412396307, 418303, 19]], 5),
]


@cache
def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def main():
    known = set()
    certificates = json.loads((HERE / "primes.json").read_text())
    for row in certificates:
        n, factors, base = (row[key] for key in ("prime", "factors", "base"))
        divisor = prod(factors)
        assert all(q in known or trial_prime(q) for q in factors)
        assert (n-1) % divisor == 0 and n < divisor * divisor
        assert pow(base, n-1, n) == 1
        assert all(gcd(pow(base, (n-1)//q, n)-1, n) == 1 for q in factors)
        known.add(n)
    checks = 0
    for d, paths, common_child in CASES:
        assert trial_prime(common_child)
        for path in paths:
            assert all(v in known or trial_prime(v) for v in path)
            root = path[0]
            assert root > 3
            if root == 67:
                assert (3**11+1) % root == 0
            else:
                assert (2**d+1) % root == 0
                for t in range(1, 400, 2):
                    a = d*t
                    assert a % (2*d) == d and (pow(2, a, root)+1) % root == 0
                    checks += 1
            assert all((q+1) % r == 0 for q,r in zip(path,path[1:]))
            assert (path[-1]+1) % common_child == 0
        assert paths[0][-1] != paths[1][-1]
    print(json.dumps({"classes":[d for d,_,_ in CASES],
                      "largePrimeCertificates":len(known),
                      "oddMultipleChecks":checks}, indent=2))


if __name__ == "__main__":
    main()
