#!/usr/bin/env python3
"""Rebuild complete binary shells with checked small and exceptional witnesses."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from byte_replay import switch_prefix_checker

PRIOR_SHA256 = "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76"
PROBE_SHA256 = "72825b0759fddfdafdba91f9f4b8e797fee412a553177a8274e69ad42ca054ee"
LARGE_MANIFEST_SHA256 = "54f8f1b18a7a74b3721ee78ed54f06df7ec8f086cf0bacaa6eaf5e3a2ffc1bed"
LARGE_COMMIT = "a3e2c4970070ec586b7c8e835ff526dccefddf79"
PROBE_COMMIT = "2ff6f31875453dff31a68d93484c9dc885edf7c8"
RESIDUE_COMMIT = "9c994d61005b85f1a080649a3043737589049fca"
RESIDUE_SHA256 = "e6d954536bbcc557c928c5945b9346cd17c203c983d9eac9d959dd0902a758cb"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def pinned(path, expected):
    raw = path.read_bytes()
    assert sha(raw) == expected, path
    return raw


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--slack", type=int, choices=(5, 6), default=5)
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--prior", type=Path, default=here.parent / "erdos396-width-twenty-four" / "verify.py")
    parser.add_argument("--first", type=Path, default=here.parent / "erdos396-binary-shell-bounds")
    parser.add_argument("--third", type=Path, default=here.parent / "erdos396-third-binary-shell")
    parser.add_argument("--fourth", type=Path, default=here.parent / "erdos396-fourth-binary-shell")
    parser.add_argument("--large", type=Path, default=here.parent / "erdos396-large-row-window")
    parser.add_argument("--probe", type=Path, default=here.parent / "erdos396-widths-26-29" / "probe-slack-6.json")
    parser.add_argument("--residue", type=Path, default=here.parent / "erdos396-binary-residue-weight")
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    assert args.jobs >= 1
    pinned(args.prior, PRIOR_SHA256)
    spec = importlib.util.spec_from_file_location("prior", args.prior)
    prior = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(prior)
    probe = json.loads(pinned(args.probe, PROBE_SHA256))
    large = json.loads(pinned(args.large / "verification.json", LARGE_MANIFEST_SHA256))
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    prior.verify_checkout(Path.cwd(), prior.FORMAL_CONJECTURES)
    prior.verify_checkout(Path.cwd() / ".lake/packages/mathlib", prior.MATHLIB)

    roots = {"first": args.first, "third": args.third, "fourth": args.fourth}
    base = {}
    for name, (_, _, modules) in prior.BASES.items():
        for module, expected in modules.items():
            base[module] = pinned(roots[name] / f"{module}.lean", expected)
    if args.slack == 6:
        base["BinaryResidueWeight"] = pinned(args.residue / "BinaryResidueWeight.lean", RESIDUE_SHA256)
    extras = {Path(name).stem: pinned(args.large / name, expected)
              for name, expected in large["modules"].items()}
    common = {module: (here / f"{module}.lean").read_bytes()
              for module in ("LeafCoverage", "CheckSmallPrimes")}
    if args.slack == 6:
        common["FastByteCoverage"] = (here / "FastByteCoverage.lean").read_bytes()
    report = {
        "lean": version, "formalConjecturesPin": prior.FORMAL_CONJECTURES, "mathlibPin": prior.MATHLIB,
        "basisCommits": {part: data[1] for part, data in prior.BASES.items()},
        "largeCommit": LARGE_COMMIT, "probeCommit": PROBE_COMMIT, "probeSha256": PROBE_SHA256,
        "priorVerifierSHA256": PRIOR_SHA256, "largeManifestSHA256": LARGE_MANIFEST_SHA256,
        "generatorSHA256": sha((here / "generate.py").read_bytes()),
        "witnessSourceSHA256": sha((here / "witnesses.cpp").read_bytes()),
        "slack": args.slack, "shells": [], "basisModules": {}, "modules": {}, "audits": {},
    }
    if args.slack == 6:
        report["basisCommits"]["residue"] = RESIDUE_COMMIT
        report["byteGeneratorSHA256"] = sha((here / "byte_replay.py").read_bytes())
    with TemporaryDirectory(prefix=f"erdos396-kernel-shell-{args.slack}-") as temporary:
        work = Path(temporary)
        binary = work / "witnesses"
        subprocess.run(["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
                        here / "witnesses.cpp", "-o", binary], check=True)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (temporary, env.get("LEAN_PATH"))))
        shell_bases, shell_parts, shell_joins = [], [], []
        generated = {}
        for row in probe:
            width = row["width"]
            witness_file = work / f"witness-{width}.tsv"
            with witness_file.open("wb") as data:
                subprocess.run([binary, str(width), str(args.slack)], stdout=data, check=True)
            source = subprocess.check_output([
                sys.executable, here / "generate.py", "--width", str(width), "--slack", str(args.slack),
                "--witnesses", witness_file, "--residuals", args.probe, "--output", work,
            ])
            shell = json.loads(source)
            expected = {(26, 5): (122438, 10), (28, 5): (174437, 13),
                        (26, 6): (621616, 50), (28, 6): (942649, 185)}
            assert (shell["masks"], shell["exceptional"]) == expected[width, args.slack]
            b, *parts, joining = shell["modules"]
            if args.slack == 6:
                for part in parts:
                    switch_prefix_checker(work / f"{part}.lean")
            shell_bases.append(b)
            shell_parts.extend(parts)
            shell_joins.append(joining)
            generated.update({m: (work / f"{m}.lean").read_bytes() for m in shell["modules"]})
            report["shells"].append(shell)
        default_archive = "generated-lean.zip" if args.slack == 5 else "generated-sixth-lean.zip"
        archive = args.archive or (here / default_archive)
        if args.archive or archive.is_file():
            with ZipFile(archive) as bundled:
                names = [f"{module}.lean" for module in generated]
                assert sorted(bundled.namelist()) == sorted(names)
                assert all(bundled.read(f"{module}.lean") == raw for module, raw in generated.items())
        inputs = base | extras
        outputs = common | generated
        all_sources = inputs | outputs
        for module, raw in all_sources.items():
            (work / f"{module}.lean").write_bytes(raw)
        report["basisModules"] = {f"{m}.lean": sha(raw) for m, raw in inputs.items()}
        report["modules"] = {f"{m}.lean": sha(raw) for m, raw in outputs.items()}

        def compile_module(module):
            raw = all_sources[module]
            if module == "BinaryResidueWeight":
                raw = raw.replace(b"#print axioms ", b"#print axioms Erdos396BinaryResidueWeight.")
            return prior.compile_module(work, env, module, raw)

        def record(audits):
            assert not report["audits"].keys() & audits.keys(), audits
            report["audits"].update(audits)

        for m in (*base, "LargeRowObstruction", *common):
            record(compile_module(m))
        with ThreadPoolExecutor(max_workers=args.jobs) as workers:
            prior_parts = [m for m in extras if "Part" in m]
            prior_joins = [m for m in extras if m.endswith("Residuals")]
            for batch in ([*shell_bases, *prior_parts], [*shell_parts, *prior_joins], shell_joins):
                for result in workers.map(compile_module, batch):
                    record(result)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
