#!/usr/bin/env python3
"""Rebuild the two-generation support and prime cutoffs from pinned Lean sources."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

WINDOW_COMMIT = "01d3aa7d001deb22ef70ee565ae5067b70f4f45e"
MASS_COMMIT = "1c605394ccabc35b48a44a15967bf6a9e6afd615"
HELPER_HASH = "efd32bd0452e18d5bc6f3ac19885695970537426ac3e1c5cf4742ae0fa432bd9"
WINDOW = {
    "ProductIndices": "62e896c6eb3f2a670926d45e7058a3f8cb6715cef93664bd95ab85bfc7d07a6b",
    "SquarefreeIndices": "727c7511766fc15871bc2259b2e07bebf6497e62e2c15d1f05494de3c954a9fa",
    "BranchSupport": "cc8d0fe2fcd6b36aefe7e69434ba582989e9f09832093035bb0a5f4b905e3039",
    "SuccessorResidue": "bbaf74fe45cb9d610c88fad88013fd0a66a6a8a608a4c5bea79448c54bf6404c",
}
MASS = {
    "BinaryOrder": "1fb1524823a89d0f11643cbf0aaca87c29a5157067beefa3f7036490cc4f2167",
    "ProgressionProduct": "853a8a2a6b1a398db60de5dfad95c229d2f9448e50170f2d79d472ff2a19d63c",
    "SeedMass": "6cf3734fd4a9afbaf4611ec532a9e0927e9e06528eb99258d865241c0ea9c698",
    "RegisteredMass": "d21f765a8e37259d336198b4c58e39d58bf34ce5a7484e60414cdbfd4cb6d69e",
    "DenominatorGap": "792c95ddb7b34e8a11aeff68c6982975ae80a59ca650313ac92ba1e889bd6f67",
    "UnitaryGap": "93102b258af617a2f5b0f4ede6ba4cb4627b30e97de34aba3a8b56072c7bc664",
}
MODULES = ("ReservedSuccessors", "WindowSupport", "ReciprocalBudget", "SmallSuccessors",
           "CutCertificates", "DepthCuts", "ThinBranch")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def compile_and_audit(prior, module, source, work, env):
    (work / f"{module}.lean").write_bytes(source)
    log = prior.compile_module(module, work, env)
    audits = {
        name: sorted(a.strip() for a in (raw or "").split(",") if a.strip())
        for name, raw in prior.REPORT.findall(log)
    }
    expected = set(re.findall(r"^#print axioms ([\w.]+)", source.decode(), re.M))
    assert expected and audits.keys() == expected, (module, expected, audits)
    assert all(set(axioms) <= prior.ALLOWED for axioms in audits.values()), (module, audits)
    return audits


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", required=True, type=Path)
    parser.add_argument("--window", type=Path, default=here.parent / "erdos1052-squarefree-window-residue")
    parser.add_argument("--mass", type=Path, default=here.parent / "erdos1052-nonfermat-abundance")
    args = parser.parse_args()
    helper = args.window / "verify.py"
    assert sha(helper.read_bytes()) == HELPER_HASH, helper
    spec = importlib.util.spec_from_file_location("prior", helper)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)

    root = args.root_reduction.read_bytes()
    assert sha(root) == prior.ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for path, expected in ((Path.cwd(), prior.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)):
        actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        assert actual == expected, (path, actual)
    gen = [sys.executable, here / "make_cuts.py"]
    assert subprocess.check_output(gen) == (here / "DepthCuts.lean").read_bytes()
    assert subprocess.check_output([*gen, "--json"]) == (here / "depth-cuts.json").read_bytes()
    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES,
        "mathlibPin": prior.MATHLIB, "registeredRootSha256": prior.ROOT_SHA256,
        "windowCommit": WINDOW_COMMIT, "massCommit": MASS_COMMIT, "verifierHelperSHA256": HELPER_HASH,
        "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": arithmetic,
    }
    bundles = (
        (args.window, WINDOW, "basisModules"),
        (args.mass, MASS, "basisModules"),
        (here, dict.fromkeys(MODULES), "modules"),
    )
    with TemporaryDirectory(prefix="erdos1052-window-support-") as temporary:
        work = Path(temporary)
        layout = work / f"{prior.ROOT_MODULE}.lean"
        layout.parent.mkdir()
        layout.write_bytes(root)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        prior.compile_module(prior.ROOT_MODULE, work, env)
        for path, records, key in bundles:
            for module, expected in records.items():
                name = f"{module}.lean"
                raw = (path / name).read_bytes()
                digest = sha(raw)
                if expected is not None:
                    assert digest == expected, (module, digest)
                audits = compile_and_audit(prior, module, raw, work, env)
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
                manifest[key][name] = digest
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
