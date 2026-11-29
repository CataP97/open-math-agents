"""Replay the Pocklington certificates and the necessary supply edges."""
from functools import cache
from math import isqrt, prod
from pathlib import Path
import json

stage = Path(__file__).resolve().parent
top = json.loads((stage / "prime-certificates.json").read_text())
selected = json.loads((stage / "selected-periods.json").read_text())
certs = {int(n): row for n, row in (top | selected["extraPrimality"]).items()}
counts = dict(modular=0, edges=0, primality=0)
Q251 = (2**1004 + 1)//17


@cache
def prime(p):
    assert p >= 2
    if p < 100_000:
        assert all(p % d for d in range(2, isqrt(p) + 1)), p
        return
    data = certs[p]
    factors = data["factors"]
    for q in set(factors):
        assert q < p
        prime(q)
    f = prod(factors)
    assert f*f > p and f*data["cofactor"] == p - 1
    assert {int(q) for q in data["witnesses"]} == set(factors)
    for q, (a, exponent, inverse) in data["witnesses"].items():
        assert exponent == (p - 1)//int(q)
        assert pow(a, p - 1, p) == 1
        assert ((pow(a, exponent, p) - 1) * inverse) % p == 1
        counts["modular"] += 2
    counts["primality"] += 1


def check_period(period, data):
    prime(period)
    closure = {int(q): p for q, p in data["source"].items()} | {17: 2, 41: 3, 7: 41}

    @cache
    def edge(s, t):
        if s == 2:
            assert pow(2, 4*period, t) == t - 1
        elif s == 3:
            assert pow(3, 764, t) == t - 1
        else:
            prime(s)
            assert s > 3 and (s + 1) % t == 0
            edge(closure[s], s)
        counts["edges"] += 1

    flag, target, *sources = data["conflict"]
    prime(target)
    assert target > 3
    if flag == "collision":
        assert len(sources) == 2 and sources[0] != sources[1]
        for s in sources:
            edge(s, target)
    else:
        assert flag == "square" and len(sources) == 1
        edge(sources[0], target**2)


if __name__ == "__main__":
    for p in certs:
        prime(p)
    for l, case in selected["periods"].items():
        check_period(int(l), case)
    top_factors = top[str(Q251)]["factors"]
    assert len(str(Q251)) == 302 and len(top_factors) == 13
    assert len(str(prod(top_factors))) == 155
    assert {str(p) for p in (5, 7, 11, 13, 17, 19, 23, 29, 31)} <= selected["periods"].keys()
    print("Certified prime periods:", len(selected["periods"]))
    print("Pocklington certificates:", counts["primality"])
    print("Exact modular identities:", counts["modular"])
    print("Necessary divisibility edges:", counts["edges"])
