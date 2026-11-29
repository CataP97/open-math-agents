#!/usr/bin/env python3
"""Rebuild the pinned inputs and the robust curved-strip bound."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LATTICE_COMMIT = "b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249"
CURVED_COMMIT = "20fb4ac60d726c807f2ffed15e54def68e57df0f"
LATTICE = {
    "ParabolicGeometry": "1d5cbb949c6361e2cbce011024dde4dcb8b6cb7de816cf59d8283ad4cf9f7942",
    "LineSpan": "4af2bd173d828f524994ab1813acdf8d4d951d29c1f8c80fb1ab27495a13144c",
    "LatticeCount": "9d1a7316c909405d3d8f872e31536371a459e13d08aca180a20c77c26e777b76",
    "EuclideanLines": "43106c7e86504190cee3fd88f4a0bdf0cabd687613ac97f200ab69639c1a8727",
}
CURVED = {
    "ConvexGap": "0d5a33c41aa6c807aa6e7263129e77f165d79188c9f1ac2430b05f6660b26c19",
    "RealLineCharts": "9933c15c6e59686d5750e8cefc9ed9c74b35bc19ffd3c8f8be42eb89d5890615",
    "RichGraph": "74222cf36ede121af79a6995ec5e6d69cd31956a4570fd3dbb2ebbbbd42c4d4e",
    "PairBudget": "29f7f088efd71b0be7ab77efd929d77a2229032b1dfc7d4a4fbf406a7e4fd3ec",
}
MODULES = ("ThreeGap", "SubsetGeometry", "RobustStrip")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def compile_module(source, work, env, expected_hash):
    raw = source.read_bytes()
    found_hash = hashlib.sha256(raw).hexdigest()
    if expected_hash:
        assert found_hash == expected_hash, (source, found_hash)
    (work / source.name).write_bytes(raw)
    result = subprocess.run(
        ["lean", "-j1", f"--root={work}", "-o", f"{source.stem}.olean", source.name],
        cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    assert result.returncode == 0, (source, result.stdout)
    assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", result.stdout), result.stdout
    expected = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
    audits = {
        lemma: sorted(axiom.strip() for axiom in (axioms or "").split(",") if axiom.strip())
        for lemma, axioms in REPORT.findall(result.stdout)
    }
    assert expected and audits.keys() == expected, (source, expected, audits)
    assert all(set(axioms) <= ALLOWED for axioms in audits.values()), (source, audits)
    return found_hash, audits


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lattice", type=Path, default=here.parent / "erdos101-parabolic-strips")
    parser.add_argument("--curved", type=Path, default=here.parent / "erdos101-curved-strips")
    args = parser.parse_args()

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for root, expected in ((Path.cwd(), FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        found = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
        assert found == expected, (root, expected, found)
    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {
        "lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
        "latticeCommit": LATTICE_COMMIT, "curvedCommit": CURVED_COMMIT,
        "latticeModules": {}, "curvedModules": {}, "modules": {}, "audits": {},
        "arithmetic": arithmetic,
    }
    bundles = (
        (args.lattice, LATTICE, "latticeModules"),
        (args.curved, CURVED, "curvedModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    with TemporaryDirectory(prefix="erdos101-robust-strips-") as temporary:
        work = Path(temporary)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        for directory, modules, key in bundles:
            for module, expected in modules.items():
                name = f"{module}.lean"
                digest, audits = compile_module(directory / name, work, env, expected)
                manifest[key][name] = digest
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
