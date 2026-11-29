"""Verify the interval cover and all its blocker primes by Lucas certificates."""
import argparse
import gzip
from hashlib import sha256
import json
from math import isqrt, prod
from pathlib import Path

from factor_tools import carry_count, lucas, v_factorial


def certify_primes(roots):
    records = {}
    todo = sorted(roots)
    while todo:
        p = todo.pop()
        if p in records:
            continue
        item = lucas(p)
        records[p] = item
        if item:
            todo.extend(q for q, _ in item["factors"])
    checked = set()
    for p, rec in sorted(records.items()):
        assert p >= 2
        if rec is None:
            assert all(p % d for d in range(2, isqrt(p) + 1))
        else:
            a = rec["base"]
            factors = rec["factors"]
            assert rec["p"] == p and 1 < a < p
            assert all(q in checked and e > 0 for q, e in factors)
            assert len({q for q, _ in factors}) == len(factors)
            assert prod(q**e for q, e in factors) == p - 1
            assert pow(a, p - 1, p) == 1
            assert all(pow(a, (p - 1)//q, p) != 1 for q, _ in factors)
        checked.add(p)
    assert roots <= checked
    return len(checked), sum(item is not None for item in records.values())


def verify(source):
    contents = source.read_bytes()
    if source.suffix == ".gz":
        contents = gzip.decompress(contents)
    data = json.loads(contents)
    assert data["width"] == 19 and not data["possible"] and not data["singles"]
    assert data["radius"] > 0
    center, radius = data["center"], data["radius"]
    start, end = center - radius, center + radius
    rows = data["intervals"]
    roots = {row["p"] for row in rows}
    certificate_nodes, lucas_checks = certify_primes(roots)
    cursor = start
    for row in rows:
        n, length, x, p, cutoff = (row[key] for key in ("begin", "length", "factor", "p", "cutoff"))
        assert n == cursor and 0 < length <= 19
        assert 0 < x <= n and n + length <= x + 19 and x % p == 0
        assert 2*(x + 18) < p**cutoff
        assert all(2*(x % p**i + 18) < p**i for i in range(1, cutoff))
        for endpoint in range(n, n + length):
            assert carry_count(p, endpoint) == v_factorial(p, 2*endpoint) - 2*v_factorial(p, endpoint) == 0
        cursor += length
    assert cursor == end + 1
    return {"endpoints": cursor - start, "intervals": len(rows), "prime_roots": len(roots),
            "certificate_nodes": certificate_nodes, "lucas_checks": lucas_checks,
            "scan_sha256": sha256(contents).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.scan), sort_keys=True, indent=2))
