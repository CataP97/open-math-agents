#!/usr/bin/env python3
"""Rebuild the lattice quartic classification and cardinality bound."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

SPLIT_COMMIT = "774adbd5e1034b85896e7c7abe3f95aaad607235"
SPLIT_HELPER = "5ced890c7873b4c41e7c5bc0b7750e2ce88969bacda0f651cd068cfeaba9efa3"
MODULES = ("QuarticMoments", "QuarticLineData", "QuarticLineCount")


def load(path, expected, name):
    assert hashlib.sha256(path.read_bytes()).hexdigest() == expected, path
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lattice", type=Path, default=here.parent / "erdos101-parabolic-strips")
    parser.add_argument("--curved", type=Path, default=here.parent / "erdos101-curved-strips")
    parser.add_argument("--ellipse", type=Path, default=here.parent / "erdos101-integral-ellipses")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos101-robust-curved-strips" / "verify.py")
    parser.add_argument("--split", type=Path, default=here.parent / "erdos101-split-quadratic-levels" / "verify.py")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    split = load(args.split, SPLIT_HELPER, "split")
    prior = load(args.prior, split.HELPER_HASH, "prior")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for directory, expected in ((Path.cwd(), prior.FORMAL_CONJECTURES),
                                (Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)):
        found = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        assert found == expected, (directory, found)
    arithmetic = subprocess.check_output([sys.executable, here / "replay.py"])
    assert arithmetic == (here / "replay.json").read_bytes()
    bundles = (
        (args.lattice, prior.LATTICE, "basisModules"),
        (args.curved, prior.CURVED, "basisModules"),
        (args.ellipse, split.ELLIPSE, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    manifest = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "latticeCommit": prior.LATTICE_COMMIT, "curvedCommit": prior.CURVED_COMMIT,
        "ellipseCommit": split.ELLIPSE_COMMIT, "splitVerifierCommit": SPLIT_COMMIT,
        "splitVerifierSHA256": SPLIT_HELPER, "priorVerifierSHA256": split.HELPER_HASH,
        "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": json.loads(arithmetic),
    }
    with TemporaryDirectory(prefix="erdos101-quartic-lines-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, sources, key in bundles:
            for module, expected in sources.items():
                name = f"{module}.lean"
                raw_hash, audits = prior.compile_module(directory / name, work, env, expected)
                manifest[key][name] = raw_hash
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
