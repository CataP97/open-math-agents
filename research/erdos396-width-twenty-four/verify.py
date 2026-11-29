#!/usr/bin/env python3
"""Build the signed Lean dependencies and every width-24 prefix in a fresh directory."""

import argparse
from concurrent.futures import ThreadPoolExecutor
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
BASES = {
    "first": ("erdos396-binary-shell-bounds", "e59e838cb5d61bf0d490b78202a2b71ff9d886b1", {
        "BinaryShell": "2d00d280ef36605db537e1672ef6730eb1968aeb55d01ebba0cfcecebcdc353a",
        "LegendreObstruction": "a0fa46907efaef0243c9f316144f1fe10b2d9030fabf7d8912a6f8c638c5eec1",
        "DigitSieve": "a050431334ee7961cb5ca3f244806e5a171c573d37655fb39cd6217a60cd8697",
        "LucasCheck": "6be3f00bba6929aea4ef7b86604972065bdafea6daa7f8c4026b74fca0533766",
    }),
    "third": ("erdos396-third-binary-shell", "e51031eb2c4c117859fbbad4b1b7934c00845b2d", {
        "FastDigitSieve": "0893b91ba31fe6a9e7dba1ae2146eb8c00fbf533fae67d1fd5a7db03e125b22d",
        "MaskChecks": "9e80c4f182736c85a7d78da0eb6e409b5b670c573c37084aa0a0665922138130",
    }),
    "fourth": ("erdos396-fourth-binary-shell", "edaaf7b05bca80e8f43d4b66b6872d68956b3897", {
        "MaskSlack": "49df7c9c418e5d3b670d1aee7989af826d2c0389039bf91a3ecf818babc559c1",
        "WitnessListMasks": "9a8962f2ee7b49121ae620c5b45f2b3fbd631a266ae5df2f14e6dc064ec3a726",
    }),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.M | re.S
)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def compile_module(work, env, module, raw):
    name = f"{module}.lean"
    compiled = subprocess.run(
        ["lean", "-j1", f"--root={work}", "-o", f"{module}.olean", name],
        cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, check=False,
    )
    assert not compiled.returncode, (module, compiled.stdout)
    assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", compiled.stdout), compiled.stdout
    required = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
    observed = {
        lemma: sorted(atom.strip() for atom in (axioms or "").split(",") if atom.strip())
        for lemma, axioms in REPORT.findall(compiled.stdout)
    }
    assert required and observed.keys() == required, (module, required, observed)
    assert all(set(axioms) <= ALLOWED for axioms in observed.values()), (module, observed)
    return observed


def verify_checkout(path, expected):
    actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    assert actual == expected, (path, expected, actual)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    for label, (folder, _, _) in BASES.items():
        parser.add_argument(f"--{label}", type=Path, default=here.parent / folder)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    verify_checkout(Path.cwd(), FORMAL_CONJECTURES)
    verify_checkout(Path.cwd() / ".lake/packages/mathlib", MATHLIB)

    certificate = json.loads((here / "certificate.json").read_text())
    parts = [p["module"] for p in certificate["parts"]]
    modules = ["Width24Base", *parts, "Width24Bound"]
    primary = {module: (here / f"{module}.lean").read_bytes() for module in modules}
    dependencies = {}
    for label, (_, _, needed) in BASES.items():
        directory = getattr(args, label).resolve()
        for module, want in needed.items():
            raw = (directory / f"{module}.lean").read_bytes()
            assert digest(raw) == want, (module, directory)
            dependencies[module] = raw

    arithmetic = json.loads(subprocess.check_output([sys.executable, here / "replay.py"], text=True))
    with TemporaryDirectory(prefix="erdos396-width24-") as directory:
        work = Path(directory)
        generated = work / "regenerated"
        subprocess.check_output([sys.executable, here / "generate.py", generated])
        for module, raw in primary.items():
            assert (generated / f"{module}.lean").read_bytes() == raw, module
        assert (generated / "certificate.json").read_bytes() == (here / "certificate.json").read_bytes()

        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (directory, env.get("LEAN_PATH"))))
        sources = dependencies | primary
        for module, raw in sources.items():
            (work / f"{module}.lean").write_bytes(raw)

        def build(module):
            return compile_module(work, env, module, sources[module])

        audits = {}
        for module in [*dependencies, "Width24Base"]:
            audits.update(build(module))
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for result in workers.map(build, parts):
                audits.update(result)
        audits.update(build("Width24Bound"))

    print(json.dumps({
        "lean": version,
        "formalConjecturesPin": FORMAL_CONJECTURES,
        "mathlibPin": MATHLIB,
        "basisCommits": {label: base[1] for label, base in BASES.items()},
        "basisModules": {f"{module}.lean": digest(raw) for module, raw in dependencies.items()},
        "modules": {f"{module}.lean": digest(raw) for module, raw in primary.items()},
        "audits": audits,
        "arithmetic": arithmetic,
    }, indent=2))


if __name__ == "__main__":
    main()
