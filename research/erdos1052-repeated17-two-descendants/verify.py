"""Check source hashes, Lean axioms, and the finite arithmetic replay."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

stage = Path(__file__).parent
expected = {
    "SimpleSources": 5,
    "TwoDescendants": 2,
    "CoreCapacity": 3,
    "PrimitiveRootSet": 2,
    "BinaryBudget": 4,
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
        assert used <= allowed and name not in audits, (name, used)
        audits[name] = sorted(used)

files = [f"{module}.lean" for module in expected] + ["README.md", "replay.py", "verify.py"]
result = {
    "lean": "4.33.1",
    "formalConjecturesCommit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlibCommit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "registeredStep": "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3",
    "registeredParentCommit": (stage / "parent-commit.txt").read_text().strip(),
    "registeredParentSourceSha256": (stage / "parent-digest.txt").read_text().strip(),
    "residualStep": "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3.H1",
    "residualParentCommit": (stage / "residual-commit.txt").read_text().strip(),
    "residualParentSourceSha256": (stage / "residual-digest.txt").read_text().strip(),
    "rootReductionGitBlob": "10c01c7ff558c9e08596993653aaa0a764ad4189",
    "layerCommit": "630bc721c1049f00c90240085b59b7c3b620313b",
    "layerGitBlobs": {
        "LayerResidues.lean": "461101a1ecaa897cfff35bee955de4291a9f1ed5",
        "PrimitiveLayers.lean": "22e334836755c854583005ae54c318e8ca365b03",
        "SeedSupport.lean": "db4aa22cad71d68b5d3f016c71954d68e599a7de",
        "LargeIndices.lean": "22cb5e48c01b42c1c3de6f6a3503d5d0b70e7411",
    },
    "orderCommit": "692bc774c41f12e3863d85ad917b1137aae391ac",
    "orderGitBlobs": {
        "OrderLayers.lean": "4ec4d13339d3e7219e88f4c9cb3928697d728f2b",
        "SquarefreeExponent.lean": "2ffc6deb9e47027394c3dcbcb90cea0acb63e510",
    },
    "scope": "Two disjoint outside descendants per primitive source and a necessary binary budget.",
    "auditedTheorems": audits,
    "independentReplay": subprocess.check_output(
        [sys.executable, str(stage / "replay.py")], text=True
    ).strip().splitlines(),
    "sha256": {name: hashlib.sha256((stage / name).read_bytes()).hexdigest() for name in files},
}
(stage / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
print(f"Verified {len(audits)} Lean axiom reports and the independent replay.")
