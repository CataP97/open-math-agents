"""Recompile the four-alphabet theorem and replay the independent enumeration."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

DIRECTORY = Path(__file__).resolve().parent
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ("RectangleCount", "FourSymbols", "AffineAlphabet", "ParametrizedLines")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
THEOREMS = {
    "rectangle_count", "encoded_corners", "ordered_words_count",
    "unoriented_words_count", "affine_coordinate_word", "four_alphabet_support_bound",
    "four_alphabet_slice_bound", "range_from_pair", "four_alphabet_affine_lines",
}


def command(*args, cwd=None):
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout)
        result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", required=True, type=Path)
    args = parser.parse_args()
    fc = args.fc.resolve()
    assert command("git", "rev-parse", "HEAD", cwd=fc).strip() == FORMAL_CONJECTURES
    assert command("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").strip() == MATHLIB
    assert "version 4.33.1" in command("lake", "env", "lean", "--version", cwd=fc)
    arithmetic = json.loads(command(sys.executable, str(DIRECTORY / "arithmetic.py")))
    with tempfile.TemporaryDirectory(prefix="four-alphabet-replay-") as tmp:
        audit = ""
        for module in MODULES:
            shutil.copyfile(DIRECTORY / f"{module}.lean", Path(tmp) / f"{module}.lean")
            audit += command(
                "lake", "env", "sh", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j 1 -DwarningAsError=true '
                '--root="$1" -o "$1/$2.olean" "$1/$2.lean"',
                "replay", tmp, module, cwd=fc,
            )
    pattern = r"'Erdos101FourAlphabet\.(\w+)' depends on axioms: \[([^\]]+)\]"
    reports = {name: sorted(x.strip() for x in axioms.split(",")) for name,axioms in re.findall(pattern,audit)}
    assert set(reports) == THEOREMS
    assert all(set(axioms) <= ALLOWED_AXIOMS for axioms in reports.values())
    print(json.dumps({"arithmetic": arithmetic, "theorems": reports}, sort_keys=True))


if __name__ == "__main__":
    main()
