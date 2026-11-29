#!/usr/bin/env python3
"""Rebuild the uniform sieve and independently replay its finite calculations."""

import argparse
import hashlib
import importlib.util
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PRIOR_VERIFY_SHA = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"
MODULES = ("PowerDeficit", "UniformWindow", "MaskBranches", "PrunedBranches", "ExampleGroups")


def checked(path, digest):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest, path
    return raw


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four")
    args = parser.parse_args()
    helper = args.prior / "verify.py"
    checked(helper, PRIOR_VERIFY_SHA)
    spec = importlib.util.spec_from_file_location("width24_verifier", helper)
    prior = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prior)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    _, commit, hashes = prior.BASES["first"]
    basis = {module: checked(args.first / f"{module}.lean", hashes[module])
             for module in ("BinaryShell", "LegendreObstruction")}
    primary = {module: (here / f"{module}.lean").read_bytes() for module in MODULES}
    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    raw = subprocess.check_output([sys.executable, here / "probe.py"])
    assert raw == (here / "probe.json").read_bytes()
    compression = json.loads(raw)
    assert sum(row["masks"] for row in compression) == 1564265
    assert sum(row["certificateSavings"] for row in compression) == 1060683
    sizes = []
    for row in compression:
        group = row["largestOddPrimeGroup"]
        assert group["lo"] == group["endpoint"] - ((1 << group["bits"]) -
            (1 << (group["bits"] - group["slack"])))
        sizes.append(sum(comb(group["bits"], j) for j in range(group["slack"] + 1)))
    assert sizes == [1586, 3214]

    audits = {}
    with TemporaryDirectory(prefix="erdos396-prefix-sieve-") as directory:
        work = Path(directory)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (directory, env.get("LEAN_PATH"))))
        for module, source in (basis | primary).items():
            (work / f"{module}.lean").write_bytes(source)
            audits.update(prior.compile_module(work, env, module, source))
    print(json.dumps({
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "basisCommit": commit,
        "basisModules": {f"{k}.lean": hashlib.sha256(v).hexdigest() for k, v in basis.items()},
        "modules": {f"{k}.lean": hashlib.sha256(v).hexdigest() for k, v in primary.items()},
        "audits": audits, "arithmetic": arithmetic, "compression": compression,
    }, indent=2))


if __name__ == "__main__":
    main()
