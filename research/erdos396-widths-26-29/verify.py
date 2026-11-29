#!/usr/bin/env python3
"""Rebuild both sets of width bounds and replay their arithmetic independently."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from generate import PRIOR_DIR, WIDTHS, load_prior

PRIOR_COMMIT = "645f65bde6add3e00cb52d58e1939badb24a627d"


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=here.parent / PRIOR_DIR)
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--third", type=Path, default=here.parent / "erdos396-third-binary-shell")
    parser.add_argument("--fourth", type=Path, default=here.parent / "erdos396-fourth-binary-shell")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    prior = load_prior(args.prior, "verify")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    dependencies = {}
    for key, (_, _, wanted) in prior.BASES.items():
        directory = getattr(args, key)
        for module, digest in wanted.items():
            raw = (directory / f"{module}.lean").read_bytes()
            assert prior.digest(raw) == digest, (module, directory)
            dependencies[module] = raw

    rows = json.loads((here / "certificate.json").read_text())["widths"]
    assert tuple(row["width"] for row in rows) == WIDTHS
    primes = [row["primesModule"] for row in rows]
    parts = [part["module"] for row in rows for part in row["parts"]]
    bounds = [row["boundModule"] for row in rows]
    shared = "WitnessPrefixes"
    primary = {module: (here / f"{module}.lean").read_bytes()
               for module in (shared, *primes, *parts, *bounds)}
    arithmetic = json.loads(subprocess.check_output(
        [sys.executable, here / "replay.py", "--prior", args.prior], text=True,
    ))

    with TemporaryDirectory(prefix="erdos396-widths-26-29-") as directory:
        work = Path(directory)
        generated = work / "regenerated"
        subprocess.check_output([
            sys.executable, here / "generate.py", "--prior", args.prior, "--output", generated,
        ])
        for module in (*primes, *parts, *bounds):
            assert (generated / f"{module}.lean").read_bytes() == primary[module], module
        assert (generated / "certificate.json").read_bytes() == (here / "certificate.json").read_bytes()

        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (directory, env.get("LEAN_PATH"))))
        sources = dependencies | primary
        for module, raw in sources.items():
            (work / f"{module}.lean").write_bytes(raw)

        def compile_one(module):
            return prior.compile_module(work, env, module, sources[module])

        audits = {}
        for module in (*dependencies, shared):
            audits.update(compile_one(module))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for phase in (primes, parts, bounds):
                for result in pool.map(compile_one, phase):
                    audits.update(result)

    print(json.dumps({
        "lean": version,
        "formalConjecturesPin": prior.FORMAL_CONJECTURES,
        "mathlibPin": prior.MATHLIB,
        "priorPackage": PRIOR_COMMIT,
        "basisCommits": {label: base[1] for label, base in prior.BASES.items()},
        "basisModules": {f"{module}.lean": prior.digest(raw) for module, raw in dependencies.items()},
        "modules": {f"{module}.lean": prior.digest(raw) for module, raw in primary.items()},
        "audits": audits,
        "arithmetic": arithmetic,
    }, indent=2))


if __name__ == "__main__":
    main()
