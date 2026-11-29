#!/usr/bin/env python3
"""Rebuild the arithmetic certificates and the thin-branch exclusions."""

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

WINDOW_COMMIT = "01d3aa7d001deb22ef70ee565ae5067b70f4f45e"
SUCCESSOR_COMMIT = "7641104cb02102d440b07af4a742e85d4392aad6"
MODULAR_COMMIT = "67943f8e988c10386ebf57806d25ac01fed00a15"
WINDOW_HELPER = "efd32bd0452e18d5bc6f3ac19885695970537426ac3e1c5cf4742ae0fa432bd9"
SUCCESSOR_HELPER = "924730f739d1a3273105531e16f45d22ce5fce7dc23f99bb38a66215b46d0561"
SUCCESSOR_MODULE = "56d8819acd52dc0c18aebe088734d585f602e71ff35b3c65367616b11463a53a"
MODULAR_MODULE = "c986109be74e03d577eda7981bbb300702d4f273315ef93b546bd43a589d861b"
DEPTHS = (17, 18, 20, 23, 25, 28, 32, 36)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def load(path, pin, name):
    assert sha(path.read_bytes()) == pin, path
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-reduction", type=Path, required=True)
    parser.add_argument("--window", default=here.parent / "erdos1052-squarefree-window-residue", type=Path)
    parser.add_argument("--successor", default=here.parent / "erdos1052-window-successor-support", type=Path)
    parser.add_argument("--modular", default=here.parent / "erdos1052-odd-exponent-409", type=Path)
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    window = load(args.window / "verify.py", WINDOW_HELPER, "window")
    successor = load(args.successor / "verify.py", SUCCESSOR_HELPER, "successor")
    assert successor.WINDOW_COMMIT == WINDOW_COMMIT
    root = args.root_reduction.read_bytes()
    assert sha(root) == window.ROOT_SHA256
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for path, commit in ((Path.cwd(), window.FORMAL_CONJECTURES),
                         (Path.cwd() / ".lake/packages/mathlib", window.MATHLIB)):
        head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
        assert head == commit, (path, head)

    generated = subprocess.check_output([sys.executable, here / "generate.py"])
    assert generated == (here / "LaterDepthArithmetic.lean").read_bytes()
    manifest = {
        "lean": version, "formalConjecturesPin": window.FORMAL_CONJECTURES,
        "mathlibPin": window.MATHLIB, "registeredRootSha256": window.ROOT_SHA256,
        "windowCommit": WINDOW_COMMIT, "successorCommit": SUCCESSOR_COMMIT, "modularCommit": MODULAR_COMMIT,
        "verifierHelpers": {"window": WINDOW_HELPER, "successor": SUCCESSOR_HELPER},
        "basisModules": {}, "modules": {}, "audits": {}, "excludedDepths": DEPTHS,
    }
    bundles = (
        (args.window, successor.WINDOW, "basisModules"),
        (args.successor, {"ReservedSuccessors": SUCCESSOR_MODULE}, "basisModules"),
        (args.modular, {"Erdos1052PocklingtonPow": MODULAR_MODULE}, "basisModules"),
        (here, {"LaterDepthArithmetic": None, "LaterDepthExclusions": None}, "modules"),
    )
    with TemporaryDirectory(prefix="erdos1052-later-depth-") as temporary:
        work = Path(temporary)
        binary = work / "search"
        subprocess.run(
            ["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
             here / "search.cpp", "-o", binary],
            check=True,
        )
        scan = subprocess.check_output([binary])
        assert scan == (here / "search.tsv").read_bytes()
        rows = [line.split() for line in scan.decode().splitlines()]
        assert [int(row[0]) for row in rows] == list(range(10, 41))
        assert tuple(int(row[0]) for row in rows if row[1] != "no-candidate" and int(row[0]) > 15) == DEPTHS
        manifest["discovery"] = {"rows": len(rows), "matchingDepths": sum(len(row) == 4 for row in rows)}
        layout = work / f"{window.ROOT_MODULE}.lean"
        layout.parent.mkdir()
        layout.write_bytes(root)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        window.compile_module(window.ROOT_MODULE, work, env)
        for folder, records, key in bundles:
            for module, expected in records.items():
                name = f"{module}.lean"
                raw = (folder / name).read_bytes()
                actual = sha(raw)
                assert expected is None or actual == expected, (name, actual)
                audits = successor.compile_and_audit(window, module, raw, work, env)
                assert not manifest["audits"].keys() & audits.keys(), audits
                manifest["audits"].update(audits)
                manifest[key][name] = actual
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
