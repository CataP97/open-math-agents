"""Verify the compiled modules, pinned inputs, and the independent replay."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

stage = Path(__file__).parent
expected = {
    "FermatSevenOrders": 5,
    "RegisteredBranch": 5,
    "FermatSevenHoles": 3,
    "FermatSevenLedger": 5,
    "LaterBinaryHoles": 1,
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
audits = {}
for module, count in expected.items():
    log = (stage / f"{module}.log").read_text()
    assert (stage / f"{module}.olean").is_file()
    assert not re.search(r"(?:error(?:\([^)]*\))?|warning):", log)
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    assert len(entries) == count, (module, log)
    for name, raw in entries:
        used = {axiom.strip() for axiom in raw.split(",") if axiom.strip()}
        assert used <= allowed and name not in audits, (name, used)
        audits[name] = sorted(used)

files = [f"{module}.lean" for module in expected] + [
    "README.md", "build-orders.py", "replay.py", "verify.py",
]
result = {
    "lean": "4.33.1",
    "formalConjecturesCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlibCommit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "registeredStep": "Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R3.H2.R1.H3",
    "registeredParentCommit": (stage / "parent-commit.txt").read_text().strip(),
    "registeredParentSourceSha256": (stage / "parent-digest.txt").read_text().strip(),
    "dependencies": {
        "fermatKernelCommit": "dabd2e6d243a559f4e1fa56f90cf768dfd0e9639",
        "FermatPrimes.lean": "e5f933da4877f55ab58915587cdfb3e81463598c",
        "Erdos1052Pocklington.lean": "3da106b9d93c65a6200780a6ae5a445e29c6ed3b",
        "Erdos1052SeedAmplification.lean": "130ebeebb1c1e117f192ac88be7f169fd71a62ca",
        "sixStratumCommit": "1cce961058e398868a055bb372ee34198955b2c2",
        "CrossExclusion.lean": "b24ef76921f967b945005d3e57bea81817f654ab",
        "FermatSixBalance.lean": "1031804df9aa3a71b19f18f1b343736e9bf9b821",
        "uniqueSupplierCommit": "1937a0e6f8d6a88446a65db0c42111354d568ebf",
        "SimpleSources.lean": "320eee4f24850f36b7292a04da34d1840dc69455",
    },
    "scope": "Full cross-orders, a directional valuation ledger, and explicit modular exclusions.",
    "auditedTheorems": audits,
    "independentReplay": subprocess.check_output(
        [sys.executable, str(stage / "replay.py")], text=True
    ).strip().splitlines(),
    "sha256": {name: hashlib.sha256((stage / name).read_bytes()).hexdigest() for name in files},
}
(stage / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(audits)} Lean axiom reports and the independent replay.")
