"""Replay the anchored estimates against the pinned project modules."""

import argparse
import base64
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).parent.resolve()
PROJECT = "cb3defb81e3b2ceb0e799f1adee18b892dde62b9"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
FOREST_COMMIT = "9eddc3861ee91327e626757fae7f6d72a03b8765"
FOREST_REDUCTION = (ROOT / "id.txt").read_text().strip() + ".R1.H2.R2"
VALID_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "anchored_product", "supplier_cap", "anchor_product_cap", "anchored_nine_bound",
    "no_nine_balance", "septic_odd_not_nine", "no_eleven_or_thirteen_balance",
    "no_twentyone_or_twentythree_balance", "septic_odd_divisor_exclusions",
}


def output(*command, cwd=None):
    return subprocess.check_output(command, cwd=cwd)


def compile_lean(fc, deps, *arguments):
    try:
        result = output("lake", "env", "sh", "-c",
                        'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j 1 "$@"',
                        "replay", str(deps), *map(str, arguments), cwd=fc)
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output.decode())
        raise
    return result.decode()


def install_registered_modules(repo, fc, deps):
    seen = set()
    out = deps / "OMAReductions"
    out.mkdir(parents=True)

    def install(module):
        if module in seen:
            return
        seen.add(module)
        stem = re.sub(r"^R_Erdos1052_erdos_1052", "Erdos1052.erdos_1052", module)
        stem = stem.replace("_R", ".R").replace("_H", ".H")
        data = output("git", "show", f"{PROJECT}:reductions/{stem}.lean", cwd=repo)
        for required in re.findall(rb"(?m)^import OMAReductions\.(\S+)", data):
            install(required.decode())
        source = fc / "OMAReductions" / f"{module}.lean"
        compiled = fc / ".lake/build/lib/lean/OMAReductions" / f"{module}.olean"
        if source.is_file() and compiled.is_file() and source.read_bytes() == data:
            (out / compiled.name).symlink_to(compiled)
            return
        entry = out / f"{module}.lean"
        entry.write_bytes(data)
        compile_lean(fc, deps, "--root", deps, "-o", entry.with_suffix(".olean"), entry)

    parent = (ROOT / "id.txt").read_text().strip() + ".R1"
    install("R_" + re.sub(r"[^A-Za-z0-9]", "_", parent))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", required=True, type=Path)
    parser.add_argument("--fc", required=True, type=Path)
    parser.add_argument("--forest-source", type=Path, help="Local copy of the pinned PR file")
    args = parser.parse_args()
    repo, fc = args.project.resolve(), args.fc.resolve()
    assert output("git", "rev-parse", "HEAD", cwd=fc).decode().strip() == FORMAL_CONJECTURES
    assert output("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").decode().strip() == MATHLIB
    assert b"version 4.33.1" in output("lake", "env", "lean", "--version", cwd=fc)
    arithmetic = json.loads(output(sys.executable, str(ROOT / "arithmetic.py")))
    if args.forest_source:
        source = args.forest_source.read_bytes()
    else:
        endpoint = (f"repos/lefttosolve2/open-math-agents/contents/"
                    f"reductions/{FOREST_REDUCTION}.lean?ref={FOREST_COMMIT}")
        source = base64.b64decode(json.loads(output("gh", "api", endpoint))["content"])
    with tempfile.TemporaryDirectory(prefix="septic-index-replay-") as temporary:
        work = Path(temporary)
        for name in ("AnchoredForest.lean", "SupplierCaps.lean", "DivisibleNine.lean",
                     "SmallIndexExclusions.lean", "generate_foundations.py", "assemble.py",
                     "forest-source.sha256", "id.txt"):
            shutil.copyfile(ROOT / name, work / name)
        (work / "pr-71556.lean").write_bytes(source)
        subprocess.run([sys.executable, "generate_foundations.py"], cwd=work, check=True)
        subprocess.run([sys.executable, "assemble.py"], cwd=work, check=True)
        deps = work / "deps"
        install_registered_modules(repo, fc, deps)
        audit = compile_lean(fc, deps, work / "Combined.lean")
        print(audit, end="")
        reports = re.findall(r"'SepticNine\.(\w+)' depends on axioms: \[([^\]]+)\]", audit)
        axioms = {name: sorted(a.strip() for a in values.split(",")) for name, values in reports}
        assert set(axioms) == THEOREMS
        assert all(set(values) <= VALID_AXIOMS for values in axioms.values())
        assert not re.search(r"(?m)^.+:\d+:\d+: error:", audit)
        print(json.dumps({"arithmetic": arithmetic, "theorems": axioms}, sort_keys=True))


if __name__ == "__main__":
    main()
