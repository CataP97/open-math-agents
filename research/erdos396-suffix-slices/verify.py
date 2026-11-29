#!/usr/bin/env python3
"""Rebuild the binary slice and progression certificates."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HELPER_HASH = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"
INTERVAL_COMMIT = "8e4f80f70ac92d16e9e70708bc2cbea29c4fe7d2"
RESIDUE_COMMIT = "9c994d61005b85f1a080649a3043737589049fca"
RESIDUE = {"BinaryResidueWeight": "e6d954536bbcc557c928c5945b9346cd17c203c983d9eac9d959dd0902a758cb"}
INTERVAL = {
    "PowerDeficit": "c30ca0927986c9286b2229525b63429d8320d81c4b19b2624efa4b6f9d3efa5a",
    "UniformWindow": "426a82bb75fd38363ae1b78715fb3b9bb046a018c5a629fb329dca5a9b2b9125",
    "MaskBranches": "308ba61a04268ad920bfc716fe97ca844f3e9e75338361c0849371d242685f2b",
    "PrunedBranches": "aa31cefd839e214e713839e776ed9b8169280dcf72b3a1cde25c8646ada3b9c9",
}
MODULES = ("StrideThreshold", "BinarySlices", "ShortProgressions", "FloorRotation", "EuclideanFloor")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--interval", type=Path, default=here.parent / "erdos396-prefix-interval-sieve")
    parser.add_argument("--residue", type=Path, default=here.parent / "erdos396-binary-residue-weight")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four" / "verify.py")
    args = parser.parse_args()
    assert sha(args.prior.read_bytes()) == HELPER_HASH
    spec = importlib.util.spec_from_file_location("prior", args.prior)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    before = [sys.executable, here / "probe.py"]
    baseline = subprocess.check_output(before)
    mixed = subprocess.check_output([*before, "--mixed", "32"])
    assert baseline == (here / "probe.ndjson").read_bytes()
    assert mixed == (here / "mixed.ndjson").read_bytes()
    statistics = [json.loads(line) for line in mixed.splitlines()]
    assert statistics[0]["stridedThresholds"] == 12000
    assert sum(row["binaryExcluded"] for row in statistics[1:]) == 691659
    assert sum(row["oddNodes"] for row in statistics[1:]) == 301408
    assert sum(row["individual"] for row in statistics[1:]) == 225415

    _, first_commit, first_hashes = prior.BASES["first"]
    first = {module: first_hashes[module] for module in ("BinaryShell", "LegendreObstruction")}
    bundles = (
        (args.first, first, "basisModules"),
        (args.interval, INTERVAL, "basisModules"),
        (args.residue, RESIDUE, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    manifest = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES,
        "mathlibPin": prior.MATHLIB, "firstCommit": first_commit,
        "intervalCommit": INTERVAL_COMMIT, "residueCommit": RESIDUE_COMMIT,
        "verifierHelperSHA256": HELPER_HASH, "basisModules": {}, "modules": {}, "audits": {},
        "baseline": [json.loads(line) for line in baseline.splitlines()], "mixed": statistics,
    }
    with TemporaryDirectory(prefix="erdos396-suffix-slices-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, sources, key in bundles:
            for module, pin in sources.items():
                name = f"{module}.lean"
                raw = (directory / name).read_bytes()
                digest = sha(raw)
                if pin is not None:
                    assert digest == pin, (name, digest)
                (work / name).write_bytes(raw)
                audit_source = raw
                if module == "BinaryResidueWeight":
                    # The pinned file uses local names and Lean reports qualified names.
                    audit_source = raw.replace(
                        b"#print axioms ", b"#print axioms Erdos396BinaryResidueWeight."
                    )
                audits = prior.compile_module(work, env, module, audit_source)
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
                manifest[key][name] = digest
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
