"""Rebuild the integer certificates and replay all formal claims in Lean."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FC_PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ("LucasCheck", "WitnessCertificate", "CertifiedPrimes", "EighteenWitness")
SOURCE_SCRIPTS = ("make_certificate.py", "neighborhood.py", "generate_lean.py")
THEOREMS = {
    "Erdos396Witness.verify", "Erdos396Witness.power_dvd_central_iff",
    "Erdos396Witness.index_lt_endpoint", "Erdos396Eighteen.powerMod_correct",
    "Erdos396Eighteen.check_prime", "Erdos396Eighteen.prime_from_list",
    "Erdos396Eighteen.row_factorizations", "Erdos396Eighteen.measured_valuations",
    "Erdos396Eighteen.witness_eighteen", "Erdos396Eighteen.all_through_seventeen",
    "Erdos396Eighteen.immediate_left_fails", "Erdos396Eighteen.immediate_right_fails",
    "Erdos396Eighteen.neighborhood_fails",
}


def run(*args, cwd=None):
    result = subprocess.run(args, cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout + result.stderr)
        result.check_returncode()
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fc", type=Path, required=True)
    args = parser.parse_args()
    fc = args.fc.resolve()
    assert run("git", "rev-parse", "HEAD", cwd=fc).strip() == FC_PIN
    assert run("git", "rev-parse", "HEAD", cwd=fc / ".lake/packages/mathlib").strip() == MATHLIB_PIN
    assert "version 4.33.1" in run("lake", "env", "lean", "--version", cwd=fc)
    with tempfile.TemporaryDirectory(prefix="erdos396-eighteen-replay-") as directory:
        work = Path(directory)
        for name in (*SOURCE_SCRIPTS, "LucasCheck.lean", "WitnessCertificate.lean"):
            shutil.copyfile(ROOT / name, work / name)
        summaries = {
            script.removesuffix(".py"): json.loads(
                run(sys.executable, str(work / script)).splitlines()[-1]
            )
            for script in SOURCE_SCRIPTS
        }
        for name in ("certificate.json", "neighborhood.json", "CertifiedPrimes.lean", "EighteenWitness.lean"):
            assert (work / name).read_bytes() == (ROOT / name).read_bytes(), name
        audit = ""
        for module in MODULES:
            audit += run(
                "lake", "env", "sh", "-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j 1 -DwarningAsError=true '
                '--root="$1" -o "$1/$2.olean" "$1/$2.lean"',
                "replay", str(work), module, cwd=fc,
            )
    matches = re.findall(r"'(Erdos396\w+\.\w+)' depends on axioms: \[([^\]]+)\]", audit)
    checked = {name: sorted(a.strip() for a in values.split(",")) for name, values in matches}
    assert set(checked) == THEOREMS
    assert all(set(used) <= AXIOMS for used in checked.values())
    print(json.dumps({"arithmetic": summaries, "theorems": checked}, sort_keys=True))


if __name__ == "__main__":
    main()
