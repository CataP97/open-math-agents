#!/usr/bin/env python3
"""Verify the pinned reductions, the support-bound proof, and the arithmetic replay."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from urllib.parse import quote

FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ("ModularTower", "SuccessorCertificates", "RegisteredSupport")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def fetch(pins, item):
    address = f"https://raw.githubusercontent.com/{pins['repo']}/{pins['revision']}/{quote(item['path'])}"
    return subprocess.check_output(
        ["curl", "--fail", "--silent", "--show-error", "--max-time", "30", address],
    )


def compile_lean(relative, work, env):
    return subprocess.run(
        ["lean", "-j1", "--root=" + str(work), "-o", str(relative.with_suffix(".olean")), str(relative)],
        cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False,
    )


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis-source", type=Path,
                        help="Use pinned local files in an OMAReductions directory")
    parser.add_argument("--reuse-basis", action="store_true",
                        help="Use objects already built in the pinned basis-source directory")
    args = parser.parse_args()
    if args.reuse_basis and args.basis_source is None:
        parser.error("--reuse-basis requires --basis-source")
    basis = args.basis_source.resolve() if args.basis_source else None
    pins = json.loads((here / "dependency-pins.json").read_text())
    assert pins["repo"] == "lefttosolve2/open-math-agents"
    assert re.fullmatch(r"[0-9a-f]{40}", pins["revision"])

    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for repo, expected in ((Path.cwd(), FORMAL_CONJECTURES),
                           (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
        assert actual == expected, (repo, expected, actual)

    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    manifest = {"lean": version, "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
                "basisCommit": pins["revision"], "basisRebuilt": not args.reuse_basis,
                "basisModules": {}, "modules": {}, "audits": {}, "arithmetic": arithmetic}
    with TemporaryDirectory(prefix="erdos1052-third-prime-") as temporary:
        work = Path(temporary)
        cached = str(basis) if args.reuse_basis else ""
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temporary, cached, env.get("LEAN_PATH")]))
        if not args.reuse_basis:
            (work / "OMAReductions").mkdir()
        for module, item in pins["modules"].items():
            assert re.fullmatch(r"[A-Za-z0-9_]+", module)
            name = Path("OMAReductions") / f"{module}.lean"
            raw = (basis / name).read_bytes() if basis else fetch(pins, item)
            assert digest(raw) == item["sha256"], name
            blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            assert blob == item["blob"], name
            if module.endswith("_H3_R3"):
                # This pin identifies the registered target. The previous module is the last import.
                manifest["registeredParent"] = item["blob"]
                continue
            manifest["basisModules"][module] = digest(raw)
            if args.reuse_basis:
                assert (basis / name.with_suffix(".olean")).is_file(), name
            else:
                (work / name).write_bytes(raw)
                compiled = compile_lean(name, work, env)
                assert not compiled.returncode, (name, compiled.stdout)
        for module in MODULES:
            name = Path(f"{module}.lean")
            raw = (here / name).read_bytes()
            shutil.copyfile(here / name, work / name)
            manifest["modules"][str(name)] = digest(raw)
            compiled = compile_lean(name, work, env)
            assert not compiled.returncode, (name, compiled.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", compiled.stdout), compiled.stdout
            required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                theorem: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
                for theorem, axioms in REPORT.findall(compiled.stdout)
            }
            assert required and observed.keys() == required, (name, required, observed)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values())
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
