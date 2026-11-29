#!/usr/bin/env python3
"""Verify the prime-gap counting proof and its sharp example."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PELL_COMMIT = "122f71103b2ca1421a102a059b66ed8c84fe8596"
PELL_HELPER = "66234c10d5a8e81f6ad84287c371ee6872983175e829562211916cb8fb78cc17"
PELL_MANIFEST = "6997f110059b97c8cb0b7727ac508080cedb4aee4497c5c88406ee7c953dd3be"
MODULES = ("IncidenceKeys", "PrimeGapCounting", "PrimeGapSharp")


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
                          ("ellipse", "erdos101-integral-ellipses"), ("split", "erdos101-split-quadratic-levels"),
                          ("pell", "erdos101-pell-lines")):
        parser.add_argument(f"--{label}", type=Path, default=here.parent / folder)
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos101-robust-curved-strips" / "verify.py")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    pell = load("pell", args.pell / "verify.py", PELL_HELPER)
    split = load("split", args.split / "verify.py", pell.SPLIT_HELPER)
    prior = load("prior", args.prior, split.HELPER_HASH)
    source_manifest = (args.pell / "verification.json").read_bytes()
    assert sha(source_manifest) == PELL_MANIFEST
    previous = json.loads(source_manifest)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version
    for directory, pin in ((Path.cwd(), prior.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)):
        found = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        assert found == pin, (directory, found)
    replay = subprocess.check_output([sys.executable, here / "replay.py"])
    assert replay == (here / "replay.json").read_bytes()
    report = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "latticeCommit": prior.LATTICE_COMMIT, "curvedCommit": prior.CURVED_COMMIT,
        "ellipseCommit": split.ELLIPSE_COMMIT, "splitCommit": pell.SPLIT_COMMIT, "pellCommit": PELL_COMMIT,
        "pellManifestSHA256": PELL_MANIFEST, "replaySHA256": sha(replay),
        "basisModules": {}, "modules": {}, "audits": {},
    }
    bundles = (
        (args.lattice, prior.LATTICE, "basisModules"),
        (args.curved, prior.CURVED, "basisModules"),
        (args.ellipse, {k: v for k,v in split.ELLIPSE.items() if k != "EllipseCounting"}, "basisModules"),
        (args.split, {"TwoLevelLines": previous["basisModules"]["TwoLevelLines.lean"]}, "basisModules"),
        (args.pell, {"PrimeGap": previous["modules"]["PrimeGap.lean"]}, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    with TemporaryDirectory(prefix="erdos101-incidences-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, pins, key in bundles:
            for module, expected in pins.items():
                name = f"{module}.lean"
                source_hash, audits = prior.compile_module(directory / name, work, env, expected)
                report[key][name] = source_hash
                assert not report["audits"].keys() & audits.keys()
                report["audits"].update(audits)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
