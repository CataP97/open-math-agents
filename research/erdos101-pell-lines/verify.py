#!/usr/bin/env python3
"""Replay the Pell line classification against the pinned geometry basis."""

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
SPLIT_MANIFEST = "94dd5f6f08f30eac050f41252f7628aa7807412f98b0e67ebe8fc8d600e1f7b7"
MODULES = ("PrimeGap", "PrimeGapResidues", "PellDirections", "PellPackets", "PellLineCount")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(name, path, expected):
    assert sha(path.read_bytes()) == expected, path
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    for label, folder in (("lattice", "erdos101-parabolic-strips"), ("curved", "erdos101-robust-curved-strips"),
                          ("ellipse", "erdos101-integral-ellipses"), ("split", "erdos101-split-quadratic-levels")):
        parser.add_argument(f"--{label}", type=Path, default=here.parent / folder)
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos101-robust-curved-strips" / "verify.py")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    split = load("split", args.split / "verify.py", SPLIT_HELPER)
    prior = load("prior", args.prior, split.HELPER_HASH)
    source_manifest = (args.split / "verification.json").read_bytes()
    assert sha(source_manifest) == SPLIT_MANIFEST
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version
    for directory, pin in ((Path.cwd(), prior.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)):
        found = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        assert found == pin, (directory, found)
    replay = subprocess.check_output([sys.executable, here / "replay.py"])
    assert replay == (here / "replay.json").read_bytes()
    verification = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "latticeCommit": prior.LATTICE_COMMIT, "curvedCommit": prior.CURVED_COMMIT,
        "ellipseCommit": split.ELLIPSE_COMMIT, "splitCommit": SPLIT_COMMIT,
        "splitManifestSHA256": SPLIT_MANIFEST, "replaySHA256": sha(replay),
        "basisModules": {}, "modules": {}, "audits": {},
    }
    ellipse = {name: digest for name, digest in split.ELLIPSE.items() if name != "EllipseCounting"}
    line_data = json.loads(source_manifest)["modules"]["TwoLevelLines.lean"]
    bundles = (
        (args.lattice, prior.LATTICE, "basisModules"),
        (args.curved, prior.CURVED, "basisModules"),
        (args.ellipse, ellipse, "basisModules"),
        (args.split, {"TwoLevelLines": line_data}, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    with TemporaryDirectory(prefix="erdos101-pell-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, pins, key in bundles:
            for module, pin in pins.items():
                name = f"{module}.lean"
                digest, audits = prior.compile_module(directory / name, work, env, pin)
                verification[key][name] = digest
                assert not verification["audits"].keys() & audits.keys()
                verification["audits"].update(audits)
    print(json.dumps(verification, indent=2))


if __name__ == "__main__":
    main()
