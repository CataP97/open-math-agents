"""Audit the kernel reports and reproduce the finite cost checks."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


stage = Path(__file__).parent
expected = {"DepthMinimum": 6, "Frontier": 5, "DigitH1": 1, "DigitH2": 1}
allowed = {"propext", "Classical.choice", "Quot.sound"}
audits = {}
for module, count in expected.items():
    own_work = module in {"DepthMinimum", "Frontier"}
    log = (stage / f"{module}.log").read_text()
    root = stage if own_work else stage / "deps"
    assert (root / f"{module}.olean").is_file()
    assert not re.search(r"error(?:\([^)]*\))?:", log)
    assert not own_work or "warning:" not in log
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    assert len(entries) == count, (module, log)
    for name, raw in entries:
        used = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
        assert used <= allowed and name not in audits, (name, used)
        audits[name] = sorted(used)
files = ["DepthMinimum.lean", "Frontier.lean", "prepare-deps.py", "README.md", "replay.py", "verify.py"]
result = {
    "lean": "4.33.1",
    "formalConjecturesCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlibCommit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "registeredStep": "Erdos396.erdos_396.R2.H2",
    "registeredParentCommit": (stage / "parent-commit.txt").read_text().strip(),
    "registeredParentSourceSha256": (stage / "parent-digest.txt").read_text().strip(),
    "digitStepDependenciesCommit": "843984aab214b6feaebc7e47c6ea32eebdccdc67",
    "scope": "Primewise optimal finite loss, exact frontier transfers, and a checked cutoff obstruction.",
    "auditedTheorems": audits,
    "independentReplay": subprocess.check_output(
        [sys.executable, str(stage / "replay.py")], text=True
    ).strip().splitlines(),
    "sha256": {name: hashlib.sha256((stage / name).read_bytes()).hexdigest() for name in files},
}
(stage / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(audits)} Lean axiom reports and the independent replay.")
