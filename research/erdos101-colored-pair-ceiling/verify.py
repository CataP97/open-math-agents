"""Replay the colored-pair budget and the exact registered implication."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).parent.resolve()
PROJECT = "a6cb37bf74587a94b233a6cd2797c59bd969b95b"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PARENT = "Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1"
MODULE = "R_" + re.sub(r"[^A-Za-z0-9]", "_", PARENT)
THEOREMS = {
    "block_pair_budget", "imbalance_bound", "near_ceiling", "ceiling_multiple",
    "marked_pair_budget", "infeasible_above_one_fifteenth", "base_intersection",
    "lifted_pair_unique", "sharp_finite_fields", "registered_from_small_density", "desargues_data",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def command(*args, cwd=None):
    try:
        return subprocess.check_output(args, cwd=cwd)
    except subprocess.CalledProcessError as error:
        sys.stderr.buffer.write(error.output)
        raise


def lean(fc, deps, *args):
    return command("lake", "env", "sh", "-c",
                   'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j 1 "$@"',
                   "replay", str(deps), *map(str, args), cwd=fc)


def dependencies(repo, fc, deps):
    out = deps / "OMAReductions"
    out.mkdir(parents=True)
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        task = re.sub(r"^R_Erdos101_erdos_101", "Erdos101.erdos_101", name)
        task = task.replace("_R", ".R").replace("_H", ".H")
        raw = command("git", "show", f"{PROJECT}:reductions/{task}.lean", cwd=repo)
        for other in re.findall(rb"(?m)^import OMAReductions\.(\S+)", raw):
            visit(other.decode())
        source = fc / "OMAReductions" / f"{name}.lean"
        compiled = fc / ".lake/build/lib/lean/OMAReductions" / f"{name}.olean"
        if source.is_file() and compiled.is_file() and source.read_bytes() == raw:
            (out / compiled.name).symlink_to(compiled)
            return
        entry = out / f"{name}.lean"
        entry.write_bytes(raw)
        lean(fc, deps, "--root", deps, "-o", entry.with_suffix(".olean"), entry)

    visit(MODULE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--fc", type=Path, required=True)
    args = parser.parse_args()
    repo, fc = args.project.resolve(), args.fc.resolve()
    assert command("git", "rev-parse", "HEAD", cwd=fc).decode().strip() == FC
    assert command("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").decode().strip() == MATHLIB
    assert b"version 4.33.1" in command("lake", "env", "lean", "--version", cwd=fc)

    arithmetic = json.loads(command(sys.executable, str(ROOT / "arithmetic.py")))
    with tempfile.TemporaryDirectory(prefix="erdos101-color-pairs-") as temporary:
        work = Path(temporary)
        parent = command("git", "show", f"{PROJECT}:reductions/{PARENT}.lean", cwd=repo)
        (work / "parent.lean").write_bytes(parent)
        for name in ("instantiate_range.py", "parent-digest.txt"):
            shutil.copyfile(ROOT / name, work / name)
        command(sys.executable, "instantiate_range.py", cwd=work)
        assert (work / "DensityRange.lean").read_bytes() == (ROOT / "DensityRange.lean").read_bytes()
        deps = work / "deps"
        dependencies(repo, fc, deps)
        parts = [f"import OMAReductions.{MODULE}",
                 (ROOT / "ColorPairAccounting.lean").read_text().strip()]
        for name in ("MarkedFourLines", "SharpBlockDesign", "DensityRange", "DesarguesData"):
            raw = (ROOT / f"{name}.lean").read_text()
            body = "\n".join(line for line in raw.splitlines() if not line.startswith("import "))
            parts.append(body.replace("/-!", "/-", 1).strip())
        combined = work / "Combined.lean"
        combined.write_text("\n\n".join(parts)+"\n")
        audit = lean(fc, deps, "-DwarningAsError=true", combined).decode()
        print(audit, end="")
        reports = re.findall(r"'Erdos101ColorPairs\.(\w+)' depends on axioms: \[([^\]]+)\]", audit)
        verified = {name: sorted(a.strip() for a in values.split(",")) for name, values in reports}
        for name in re.findall(r"'Erdos101ColorPairs\.(\w+)' does not depend on any axioms", audit):
            verified[name] = []
        assert set(verified) == THEOREMS
        assert all(set(values) <= AXIOMS for values in verified.values())
        print(json.dumps({"arithmetic": arithmetic, "theorems": verified,
                          "assembledSha256": hashlib.sha256(combined.read_bytes()).hexdigest()},
                         sort_keys=True))


if __name__ == "__main__":
    main()
