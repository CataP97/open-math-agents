"""Audit the checked Lean declarations and replay the exact finite examples."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

stage = Path(__file__).parent
counts = {
    "FreshWitness": 4,
    "RealizeLines": 3,
    "AnchorGraph": 2,
    "PlaneLines": 2,
    "ParabolaGraphs": 3,
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
audits = {}
for module, count in counts.items():
    log = (stage / f"{module}.log").read_text()
    assert (stage / f"{module}.olean").is_file()
    assert not re.search(r"(?:error(?:\([^)]*\))?|warning):", log)
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    assert len(entries) == count, (module, log)
    for declaration, raw in entries:
        used = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
        assert used <= allowed and declaration not in audits, (declaration, used)
        audits[declaration] = sorted(used)

files = [f"{module}.lean" for module in counts] + ["README.md", "replay.py", "verify.py"]
result = {
    "lean": "4.33.1",
    "formalConjecturesCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlibCommit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "registeredProblem": "Erdos101.erdos_101",
    "relatedReduction": "Erdos101.erdos_101.R19.H2",
    "relatedReductionCommit": "f306b81b95abf1b58cc8ae2560c8dfe98256b82f",
    "relatedReductionSourceSha256": "7ebd56835fba6c40d3e3b47e2b9c2bd0bab42de100deb62d5efca8e9a0f56f76",
    "reusedParabolaSourceGitBlob": "364de3d74cf9a81cd123d796832acf1b750d7e66",
    "scope": "Exact finite realizations of prescribed rich edges and rich triangles.",
    "auditedTheorems": audits,
    "independentReplay": subprocess.check_output(
        [sys.executable, str(stage / "replay.py")], text=True
    ).strip().splitlines(),
    "sha256": {name: hashlib.sha256((stage / name).read_bytes()).hexdigest() for name in files},
}
(stage / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(audits)} Lean axiom reports and the independent replay.")
