#!/usr/bin/env python3
"""Rebuild the discriminant bound for integral ellipses."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ELLIPSE_COMMIT = "02b7c80e253831c20f7773330bb1a3a2a1d05b12"
HELPER_HASH = "36b39297dcbf6a614ea337fdbe57c54e167d9d404ede2a608eda8a5b0f1efa25"
ELLIPSE = {
    "EllipsePolynomial": "6aa1afaa0f087e5bec6b00ccbfc1f716f1e26f4d3ce9a7c749a402df453239b5",
    "LatticeLine": "a8490a7b353f1e72c03eb430475999d42623cbc1556dda62e6183063657ab963",
    "RichEllipseLine": "d23cd030774ddee18a017631797c2c32b58dde22ad072ddd21fd8f4219b9478d",
    "EllipseCounting": "9a2dcb16cd47d829c18a0adf75751a320d0213a07ad58f5d380df376140fe056",
}
MODULES = ("FormBasis", "SquareResidues", "DirectionsByResidue", "EllipseDivisorGrowth")


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ellipse", type=Path, default=here.parent / "erdos101-integral-ellipses")
    parser.add_argument("--lattice", type=Path, default=here.parent / "erdos101-parabolic-strips")
    parser.add_argument("--curved", type=Path, default=here.parent / "erdos101-curved-strips")
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos101-robust-curved-strips" / "verify.py")
    args = parser.parse_args()

    source = args.prior.read_bytes()
    assert hashlib.sha256(source).hexdigest() == HELPER_HASH, args.prior
    spec = importlib.util.spec_from_file_location("prior", args.prior)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for path, expected in ((Path.cwd(), prior.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)):
        found = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        assert found == expected, (path, expected, found)
    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES,
        "mathlibPin": prior.MATHLIB, "latticeCommit": prior.LATTICE_COMMIT,
        "curvedCommit": prior.CURVED_COMMIT, "ellipseCommit": ELLIPSE_COMMIT,
        "verifierHelperSHA256": HELPER_HASH,
        "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": arithmetic,
    }
    bundles = (
        (args.lattice, prior.LATTICE, "basisModules"),
        (args.curved, prior.CURVED, "basisModules"),
        (args.ellipse, ELLIPSE, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    with TemporaryDirectory(prefix="erdos101-ellipse-divisor-growth-") as temporary:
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
