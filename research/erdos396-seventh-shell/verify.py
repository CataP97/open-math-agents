#!/usr/bin/env python3
"""Check both seventh-shell scans and the Lean certificates for the residuals."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PRIOR_HASH = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"
LARGE_HASH = "54f8f1b18a7a74b3721ee78ed54f06df7ec8f086cf0bacaa6eaf5e3a2ffc1bed"
LARGE_COMMIT = "a3e2c4970070ec586b7c8e835ff526dccefddf79"
EXPECTED = {26: (26, 30, 2804012, 1324134, 1479235, 643),
            28: (28, 32, 4514873, 2173903, 2339953, 1017)}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read_checked(path, digest):
    raw = path.read_bytes()
    assert sha(raw) == digest
    return raw


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--large", type=Path, default=here.parent / "erdos396-large-row-window")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four" / "verify.py")
    parser.add_argument("--jobs", type=int, default=3)
    args = parser.parse_args()
    read_checked(args.prior, PRIOR_HASH)
    spec = importlib.util.spec_from_file_location("prior", args.prior)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version and args.jobs > 0
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)
    large = json.loads(read_checked(args.large / "verification.json", LARGE_HASH))
    _, first_commit, pins = prior.BASES["first"]
    core = {mod: read_checked(args.first / f"{mod}.lean", pins[mod])
            for mod in ("BinaryShell", "LegendreObstruction")}
    core["LargeRowObstruction"] = read_checked(
        args.large / "LargeRowObstruction.lean", large["modules"]["LargeRowObstruction.lean"])
    verification = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "firstCommit": first_commit, "largeCommit": LARGE_COMMIT,
        "priorVerifierSHA256": PRIOR_HASH, "largeManifestSHA256": LARGE_HASH,
        "counts": {}, "residualSHA256": {}, "basisModules": {}, "modules": {}, "audits": {},
    }
    with TemporaryDirectory(prefix="erdos396-seventh-") as temporary:
        work = Path(temporary)
        for program in ("search", "audit_small"):
            subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                            here / f"{program}.cpp", "-o", work / program], check=True)
        for width, expected in EXPECTED.items():
            results = []
            for program in ("search", "audit_small"):
                run = subprocess.run([work / program, str(width)], capture_output=True, check=True)
                assert tuple(map(int, run.stderr.split())) == expected
                rows = sorted(map(int, run.stdout.splitlines()))
                assert len(rows) == len(set(rows)) == expected[-1]
                results.append(rows)
            assert results[0] == results[1]
            residuals = work / f"endpoints-{width}.txt"
            residuals.write_text("".join(f"{x}\n" for x in results[0]))
            records = subprocess.check_output([sys.executable, here / "audit_large.py", str(width), residuals])
            report = json.loads(records)
            assert report["largeSquareCutoff"] == expected[-1]
            assert report["solutions"] == report["otherValuation"] == 0
            (work / f"large-{width}.json").write_bytes(records)
            verification["residualSHA256"][str(width)] = sha(records)
            verification["counts"][str(width)] = {
                "bits": expected[1], "total": expected[2], "binary": expected[3],
                "smallOddPrime": expected[4], "largePrime": expected[5],
                "largestWitness": max(row["prime"] for row in report["witnesses"]),
            }
        groups = json.loads(subprocess.check_output([sys.executable, here / "generate.py", work, work]))
        new = {"FactorialPrimeRows": (here / "FactorialPrimeRows.lean").read_bytes()}
        parts, aggregates = [], []
        for entry in groups:
            parts.extend(entry["modules"][:-1])
            aggregates.append(entry["modules"][-1])
            for name in entry["modules"]:
                new[name] = (work / f"{name}.lean").read_bytes()
        sources = core | new
        for mod, raw in sources.items():
            (work / f"{mod}.lean").write_bytes(raw)
        verification["basisModules"] = {f"{mod}.lean": sha(raw) for mod, raw in core.items()}
        verification["modules"] = {f"{mod}.lean": sha(raw) for mod, raw in new.items()}
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))

        def build(mod):
            return prior.compile_module(work, env, mod, sources[mod])

        def record(audits):
            assert not verification["audits"].keys() & audits.keys()
            verification["audits"].update(audits)

        for module in (*core, "FactorialPrimeRows"):
            record(build(module))
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for phase in (parts, aggregates):
                for result in workers.map(build, phase):
                    record(result)
    print(json.dumps(verification, indent=2))


if __name__ == "__main__":
    main()
