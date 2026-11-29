#!/usr/bin/env python3
"""Replay both exhaustive eighth-shell searches and check the remaining valuations."""

import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

EXPECTED = {
    26: (26, 31, 11460949, 5708472, 5747675, 4802),
    28: (28, 33, 19548046, 10029475, 9510499, 8072),
}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    results = {}
    with TemporaryDirectory(prefix="erdos396-eighth-") as temporary:
        work = Path(temporary)
        executables = []
        for source in ("search", "audit_small"):
            path = work / source
            subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                            here / f"{source}.cpp", "-o", path], check=True)
            executables.append(path)
        for width, counts in EXPECTED.items():
            residuals = []
            for executable in executables:
                report = subprocess.run([executable, str(width)], capture_output=True, check=True)
                assert tuple(map(int, report.stderr.split())) == counts
                rows = sorted(map(int, report.stdout.splitlines()))
                assert len(rows) == len(set(rows)) == counts[-1]
                residuals.append(rows)
            assert residuals[0] == residuals[1]
            _, bits, total, binary, small, large = counts
            assert total == binary + small + large == sum(comb(bits, k) for k in range(9))
            data = "".join(f"{n}\n" for n in residuals[0]).encode()
            path = work / f"residual-{width}.txt"
            path.write_bytes(data)
            witnesses = subprocess.check_output([sys.executable, here / "audit_large.py", str(width), path])
            audit = json.loads(witnesses)
            assert audit["largeSquareCutoff"] == large
            assert audit["otherValuation"] == audit["solutions"] == 0
            assert [row["endpoint"] for row in audit["witnesses"]] == residuals[0]
            results[str(width)] = {
                "bits": bits, "masks": total, "binaryDeficits": binary,
                "smallOddPrimeDeficits": small, "largePrimeDeficits": large,
                "largestWitness": max(row["prime"] for row in audit["witnesses"]),
                "residualsSHA256": sha(data), "witnessesSHA256": sha(witnesses),
            }
    sources = {name: sha((here / name).read_bytes())
               for name in ("search.cpp", "audit_small.cpp", "audit_large.py")}
    print(json.dumps({"sources": sources, "shells": results}, indent=2))


if __name__ == "__main__":
    main()
