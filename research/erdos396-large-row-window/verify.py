#!/usr/bin/env python3
"""Rebuild the exact obstruction proofs from the signed sixth-shell residual table."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate import PROBE_SHA256, read_checked

PROBE_COMMIT = "2ff6f31875453dff31a68d93484c9dc885edf7c8"
PRIOR_VERIFY_SHA = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"


def check_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def check_probe(rows, groups):
    report = {}
    for row, group in zip(rows, groups, strict=True):
        width = row["width"]
        assert width == group["width"] and row["slack"] == 6
        listed = [n for part in group["parts"] for n in part["endpoints"]]
        witness = {entry["endpoint"]: entry for entry in row["largePrimeWitnesses"]}
        assert listed == sorted(witness) and len(witness) == row["largePrimeBlocked"]
        for n, item in witness.items():
            p = item["prime"]
            offset = n % p
            assert check_prime(p) and p > width and 2 * n < p*p
            assert offset < width and 2 * offset < p
            assert (n - offset) > 0 and (n - offset) % p == 0
            assert item["capacity"] == 0 and item["demand"] == 1
        report[str(width)] = {
            "certifiedEndpoints": len(witness),
            "maxWitnessPrime": max(x["prime"] for x in witness.values()),
            "distinctPrimes": len({x["prime"] for x in witness.values()}),
            "lucasNodesAcrossParts": sum(x["primeSteps"] for x in group["parts"]),
        }
    return report


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four")
    parser.add_argument("--probe", type=Path,
                        default=here.parent / "erdos396-widths-26-29" / "probe-slack-6.json")
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()

    file = args.prior / "verify.py"
    read_checked(file, PRIOR_VERIFY_SHA)
    spec = importlib.util.spec_from_file_location("width24_verifier", file)
    prior = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    _, base_commit, hashes = prior.BASES["first"]
    basis = {}
    for module in ("BinaryShell", "LegendreObstruction", "LucasCheck"):
        basis[module] = read_checked(args.first / f"{module}.lean", hashes[module])
    groups = json.loads((here / "groups.json").read_text())
    rows = json.loads(read_checked(args.probe, PROBE_SHA256))
    arithmetic = check_probe(rows, groups)
    parts = [part["module"] for row in groups for part in row["parts"]]
    aggregates = [row["aggregate"] for row in groups]
    shared = "LargeRowObstruction"
    primary = {module: (here / f"{module}.lean").read_bytes()
               for module in (shared, *parts, *aggregates)}
    sources = basis | primary

    with TemporaryDirectory(prefix="erdos396-large-row-") as directory:
        work = Path(directory)
        generated = work / "generated"
        subprocess.check_output([
            sys.executable, here / "generate.py", "--probe", args.probe,
            "--generator", args.prior / "generate.py", "--output", generated,
        ])
        for module in (*parts, *aggregates):
            assert (generated / f"{module}.lean").read_bytes() == primary[module], module
        assert (generated / "groups.json").read_bytes() == (here / "groups.json").read_bytes()

        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (directory, env.get("LEAN_PATH"))))
        for module, raw in sources.items():
            (work / f"{module}.lean").write_bytes(raw)

        def build(module):
            return prior.compile_module(work, env, module, sources[module])

        audits = {}
        for module in (*basis, shared):
            audits.update(build(module))
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for phase in (parts, aggregates):
                for result in workers.map(build, phase):
                    audits.update(result)
    print(json.dumps({
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "basisCommit": base_commit, "probeCommit": PROBE_COMMIT, "probeSha256": PROBE_SHA256,
        "basisModules": {f"{mod}.lean": hashlib.sha256(raw).hexdigest() for mod, raw in basis.items()},
        "modules": {f"{mod}.lean": hashlib.sha256(raw).hexdigest() for mod, raw in primary.items()},
        "audits": audits, "arithmetic": arithmetic,
    }, indent=2))


if __name__ == "__main__":
    main()
