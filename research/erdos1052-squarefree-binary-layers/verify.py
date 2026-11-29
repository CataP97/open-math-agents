"""Check source hashes, permitted Lean axioms, and the independent replay."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

stage = Path(__file__).parent
expected = {
    "LayerResidues": 4,
    "PrimitiveLayers": 4,
    "SeedSupport": 4,
    "LargeIndices": 2,
    "LayerCapacity": 5,
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
audits = {}
for module, count in expected.items():
    log = (stage / f"{module}.log").read_text()
    assert (stage / f"{module}.olean").is_file()
    assert not re.search(r"(?:error(?:\([^)]*\))?|warning):", log)
    results = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    assert len(results) == count, (module, log)
    for name, raw in results:
        used = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
        assert used <= allowed, (name, used)
        assert name not in audits
        audits[name] = sorted(used)

files = [f"{module}.lean" for module in expected] + ["README.md", "replay.py", "verify.py"]
result = {
    "lean": "4.33.1",
    "formalConjecturesCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlibCommit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "registeredStep": "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3",
    "registeredParentCommit": (stage / "parent-commit.txt").read_text().strip(),
    "registeredParentSourceSha256": (stage / "parent-digest.txt").read_text().strip(),
    "rootReductionGitBlob": "10c01c7ff558c9e08596993653aaa0a764ad4189",
    "companionCommit": "692bc774c41f12e3863d85ad917b1137aae391ac",
    "companionGitBlobs": {
        "OrderLayers.lean": "4ec4d13339d3e7219e88f4c9cb3928697d728f2b",
        "SquarefreeExponent.lean": "2ffc6deb9e47027394c3dcbcb90cea0acb63e510",
    },
    "scope": "A lower bound on the registered product and an off-seed valuation budget.",
    "auditedTheorems": audits,
    "independentReplay": subprocess.check_output(
        [sys.executable, str(stage / "replay.py")], text=True
    ).strip(),
    "sha256": {name: hashlib.sha256((stage / name).read_bytes()).hexdigest() for name in files},
}
(stage / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(audits)} Lean axiom reports and the independent replay.")
