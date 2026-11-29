#!/usr/bin/env python3
"""Check the extra-simple-prime bound with the signed unitary support basis."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

SUPPORT_COMMIT = "7641104cb02102d440b07af4a742e85d4392aad6"
SUPPORT_HELPER = "924730f739d1a3273105531e16f45d22ce5fce7dc23f99bb38a66215b46d0561"
SUPPORT_MANIFEST = "2bb092279d3cf49dfb766236cd4c89954b3ed14d6de0a1602661e27a4883ac47"
MODULES = ("RepeatedMass", "AdditionalMass", "SimpleSuccessors", "SmallWindows", "AtLeastThree")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(name, path, digest):
    assert sha(path.read_bytes()) == digest, path
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", type=Path, required=True)
    for label, folder in (("window", "erdos1052-squarefree-window-residue"),
                          ("support", "erdos1052-window-successor-support"),
                          ("mass", "erdos1052-nonfermat-abundance")):
        parser.add_argument(f"--{label}", type=Path, default=here.parent / folder)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    support = load("support", args.support / "verify.py", SUPPORT_HELPER)
    window = load("window", args.window / "verify.py", support.HELPER_HASH)
    raw_manifest = (args.support / "verification.json").read_bytes()
    assert sha(raw_manifest) == SUPPORT_MANIFEST
    previous = json.loads(raw_manifest)["modules"]
    root = args.root_reduction.read_bytes()
    assert sha(root) == window.ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version
    for directory, pin in ((Path.cwd(), window.FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", window.MATHLIB)):
        actual = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        assert actual == pin, (directory, actual)
    replay = subprocess.check_output([sys.executable, here / "replay.py"])
    assert replay == (here / "replay.json").read_bytes()
    verification = {
        "lean": version, "formalConjecturesPin": window.FORMAL_CONJECTURES,
        "mathlibPin": window.MATHLIB, "registeredRootSHA256": window.ROOT_SHA256,
        "windowCommit": support.WINDOW_COMMIT, "massCommit": support.MASS_COMMIT,
        "supportCommit": SUPPORT_COMMIT, "supportManifestSHA256": SUPPORT_MANIFEST,
        "replaySHA256": sha(replay), "basisModules": {}, "modules": {}, "audits": {},
    }
    with TemporaryDirectory(prefix="erdos1052-extra-simple-") as temporary:
        work = Path(temporary)
        source = work / f"{window.ROOT_MODULE}.lean"
        source.parent.mkdir()
        source.write_bytes(root)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        window.compile_module(window.ROOT_MODULE, work, env)
        needed = ("ReservedSuccessors", "WindowSupport", "ReciprocalBudget")
        bundles = (
            (args.window, support.WINDOW, "basisModules"),
            (args.mass, support.MASS, "basisModules"),
            (args.support, {mod: previous[f"{mod}.lean"] for mod in needed}, "basisModules"),
            (here, dict.fromkeys(MODULES), "modules"),
        )
        for directory, pins, key in bundles:
            for module, pin in pins.items():
                name = f"{module}.lean"
                raw = (directory / name).read_bytes()
                digest = sha(raw)
                assert pin is None or digest == pin, name
                audits = support.compile_and_audit(window, module, raw, work, env)
                assert not verification["audits"].keys() & audits.keys()
                verification["audits"].update(audits)
                verification[key][name] = digest
    print(json.dumps(verification, indent=2))


if __name__ == "__main__":
    main()
