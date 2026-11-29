"""Assemble the pinned proofs for the explicit Erdős #643(i) asymptotics."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
GRAPH_COMMIT = "8822f7ddef30fadbd92e1c6ab4ed897af356af5e"
DESK_COMMIT = "84d714099a8f632107bf61904c12946cff9822a3"
GRAPH_MODULES = (
    "ErdosProblems.Erdos765.Definitions",
    "PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Basic",
    "PrimeNumberTheoremAnd.Mathlib.Analysis.Asymptotics.Asymptotics",
    "PrimeNumberTheoremAnd.Mathlib.Algebra.Notation.Support",
    "PrimeNumberTheoremAnd.Sobolev",
    "ErdosProblems.Erdos765.Bounds",
    "PrimeNumberTheoremAnd.Fourier",
    "PrimeNumberTheoremAnd.SmoothExistence",
    "PrimeNumberTheoremAnd.Defs",
    "PrimeNumberTheoremAnd.Wiener",
    "PrimeNumberTheoremAnd.Consequences",
    "ErdosProblems.Erdos765.Asymptotics",
    "ErdosProblems.Erdos765",
)
BASE = "Erdos643.erdos_643.parts.ii.R1"
REDUCTION_MODULE = "OMAReductions.R_" + BASE.replace(".", "_")
GRAPH_RAW = f"https://raw.githubusercontent.com/plby/lean-proofs/{GRAPH_COMMIT}/src/latest"
DESK_RAW = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{DESK_COMMIT}"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def module_path(module):
    return Path(*module.split(".")).with_suffix(".lean")


def download(url, path):
    path.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        ["curl", "--fail", "--silent", "--show-error", "--retry", "1", "--max-time", "35",
         url, "--output", str(path)],
        check=True,
    )


def checked_module(root, module, env):
    source = root / module_path(module)
    build = subprocess.run(
        ["lean", f"--root={root}", "-o", str(source.with_suffix(".olean")), str(source)],
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        check=False,
    )
    if build.returncode:
        raise SystemExit(build.stdout)
    print(module, flush=True)
    return build.stdout


def main():
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != FORMAL_CONJECTURES or not os.environ.get("LEAN_PATH"):
        raise SystemExit("Run inside the pinned formal-conjectures checkout with lake env.")
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix="verify-erdos643-") as scratch:
        root = Path(scratch)
        env = {**os.environ, "LEAN_PATH": str(root) + os.pathsep + os.environ["LEAN_PATH"]}
        for module in GRAPH_MODULES:
            rel = module_path(module)
            download(f"{GRAPH_RAW}/{rel.as_posix()}", root / rel)
            checked_module(root, module, env)

        download(f"{DESK_RAW}/reductions/{BASE}.lean", root / module_path(REDUCTION_MODULE))
        checked_module(root, REDUCTION_MODULE, env)
        for k in (1, 2):
            module = f"PartIIH{k}"
            path = root / module_path(module)
            download(f"{DESK_RAW}/proofs/{BASE}.H{k}.lean", path)
            renamed, count = re.subn(
                r"\btheorem OMA\.solution\b",
                f"theorem OMA.erdos643_part_ii_H{k}",
                path.read_text(),
            )
            if count != 1:
                raise SystemExit(f"Expected exactly one theorem to rename in {module}.")
            path.write_text(renamed)
            checked_module(root, module, env)

        for module in ("RankTwo", "Answer", "CycleBridge", "Combined"):
            rel = module_path(module)
            shutil.copyfile(here / rel, root / rel)
            report = checked_module(root, module, env)
        match = re.search(r"'Erdos643SmallRanks.parts_i_explicit' depends on axioms: \[([^\]]+)\]", report)
        if match is None or {x.strip() for x in match[1].split(",")} - ALLOWED_AXIOMS:
            raise SystemExit(report)
        print(report.strip())

        relative = module_path("ValueSubmission")
        shutil.copyfile(here / relative, root / relative)
        checked_module(root, "ValueSubmission", env)


if __name__ == "__main__":
    main()
