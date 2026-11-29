"""Rebuild the witness table and check it with the pinned Lean kernel."""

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
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
APPROVED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    "verify", "power_dvd_central_iff", "index_lt_endpoint",
    "all_through_sixteen", "largest_endpoint_fails_next",
} | {f"witness_{k}" for k in range(17)}


def command(*arguments, cwd=None):
    try:
        return subprocess.check_output(arguments, cwd=cwd, text=True)
    except subprocess.CalledProcessError as error:
        sys.stderr.write(error.output)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True)
    args = parser.parse_args()
    fc = args.fc.resolve()
    assert command("git", "rev-parse", "HEAD", cwd=fc).strip() == FC_COMMIT
    assert command("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").strip() == MATHLIB_COMMIT
    assert "version 4.33.1" in command("lake", "env", "lean", "--version", cwd=fc)
    with tempfile.TemporaryDirectory(prefix="erdos396-witness-") as directory:
        work = Path(directory)
        shutil.copyfile(ROOT / "generate_witnesses.py", work / "generate_witnesses.py")
        arithmetic = json.loads(command(sys.executable, "generate_witnesses.py", cwd=work))
        for name in ("Witnesses.lean", "witnesses.json"):
            assert (work / name).read_bytes() == (ROOT / name).read_bytes()
        parts = [(ROOT / "WitnessCertificate.lean").read_text().strip()]
        for path in (work / "Witnesses.lean", ROOT / "Unextendable.lean"):
            parts.append(path.read_text().split("\n", 1)[1].replace("/-!", "/-", 1).strip())
        combined = work / "Combined.lean"
        combined.write_text("\n\n".join(parts) + "\n")
        audit = command("lake", "env", "lean", "-j", "1", "-DwarningAsError=true",
                        str(combined), cwd=fc)
        print(audit, end="")
        reports = re.findall(r"'Erdos396Witness\.(\w+)' depends on axioms: \[([^\]]+)\]", audit)
        axioms = {name: sorted(a.strip() for a in values.split(",")) for name, values in reports}
        for name in re.findall(r"'Erdos396Witness\.(\w+)' does not depend on any axioms", audit):
            axioms[name] = []
        assert set(axioms) == EXPECTED
        assert all(set(values) <= APPROVED_AXIOMS for values in axioms.values())
        print(json.dumps({"arithmetic": arithmetic, "theorems": axioms,
                          "assembledSha256": hashlib.sha256(combined.read_bytes()).hexdigest()},
                         sort_keys=True))


if __name__ == "__main__":
    main()
