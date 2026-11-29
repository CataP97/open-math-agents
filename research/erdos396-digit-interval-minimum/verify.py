#!/usr/bin/env python3
"""Rebuild the digit-table certificate and independently replay the probe."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HELPER_SHA256 = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"
INTERVAL_COMMIT = "8e4f80f70ac92d16e9e70708bc2cbea29c4fe7d2"
INTERVAL = {
    "PowerDeficit": "c30ca0927986c9286b2229525b63429d8320d81c4b19b2624efa4b6f9d3efa5a",
    "UniformWindow": "426a82bb75fd38363ae1b78715fb3b9bb046a018c5a629fb329dca5a9b2b9125",
    "MaskBranches": "308ba61a04268ad920bfc716fe97ca844f3e9e75338361c0849371d242685f2b",
    "PrunedBranches": "aa31cefd839e214e713839e776ed9b8169280dcf72b3a1cde25c8646ada3b9c9",
}
MODULES = ("ResidueDigits", "IntervalTable", "DigitExamples")


def load_checked(file, expected=None):
    raw = file.read_bytes()
    if expected is not None:
        assert hashlib.sha256(raw).hexdigest() == expected, file
    return raw


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--interval", type=Path, default=here.parent / "erdos396-prefix-interval-sieve")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four" / "verify.py")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "c++"))
    args = parser.parse_args()

    load_checked(args.prior, HELPER_SHA256)
    spec = importlib.util.spec_from_file_location("prior", args.prior)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    assert (here / "DigitExamples.lean").read_bytes() == subprocess.check_output(
        [sys.executable, here / "make_examples.py"])
    _, first_commit, first_hashes = prior.BASES["first"]
    first = dict((module, first_hashes[module]) for module in ("BinaryShell", "LegendreObstruction"))
    bundles = (
        (args.first, first, "basisModules"),
        (args.interval, INTERVAL, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    manifest = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES,
        "mathlibPin": prior.MATHLIB, "firstCommit": first_commit,
        "intervalCommit": INTERVAL_COMMIT, "verifierHelperSHA256": HELPER_SHA256,
        "basisModules": {}, "modules": {}, "audits": {},
    }
    with TemporaryDirectory(prefix="erdos396-digit-interval-") as temporary:
        work = Path(temporary)
        probe = work / "probe"
        subprocess.run([args.cxx, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                        here / "probe.cpp", "-o", probe], check=True)
        raw = subprocess.check_output([probe])
        assert raw == (here / "probe.ndjson").read_bytes()
        cases = [json.loads(line) for line in raw.splitlines()]
        assert cases[0]["integerIntervalsChecked"] == 48000
        full = [row for row in cases[1:] if row["cut"] == 0]
        assert sum(row["nodes"] for row in full if not row["exactMinima"]) == 503582
        assert sum(row["nodes"] for row in full if row["exactMinima"]) == 494093
        manifest["arithmetic"] = cases
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, records, key in bundles:
            for module, expected in records.items():
                name = f"{module}.lean"
                source = load_checked(directory / name, expected)
                (work / name).write_bytes(source)
                audits = prior.compile_module(work, env, module, source)
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
                manifest[key][name] = hashlib.sha256(source).hexdigest()
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
