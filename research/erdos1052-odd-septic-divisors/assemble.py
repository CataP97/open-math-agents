"""Build a one-file replay so Lean starts only once."""

from pathlib import Path


ROOT = Path(__file__).parent
MODULES = (
    "ForestFoundations",
    "AnchoredForest",
    "SupplierCaps",
    "DivisibleNine",
    "SmallIndexExclusions",
)

parts = []
for name in MODULES:
    content = (ROOT / f"{name}.lean").read_text()
    if parts:
        content = content.split("\n", 1)[1].replace("/-!", "/-", 1)
    parts.append(content.strip())
(ROOT / "Combined.lean").write_text("\n\n".join(parts) + "\n")
