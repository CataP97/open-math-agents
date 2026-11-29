"""Reuse the forest lemmas from the checked proof in PR #71556."""

import hashlib
from pathlib import Path
import re


STAGE = Path(__file__).parent
SOURCE = STAGE / "pr-71556.lean"
DECLARATIONS = (
    "label_facts",
    "graham_leaf_bound",
    "two_mul_le_succ",
    "B_anti",
    "B_ge_one",
    "mersenne_tail_aux",
    "mersenne_ge_8191",
    "l3_ge_47",
    "two_pow_of_only_two",
)

raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == (STAGE / "forest-source.sha256").read_text().strip()
source = raw.decode("utf-8")
sections = {}
matches = list(re.finditer(r"(?m)^private lemma (\w+)", source))
for start, end in zip(matches, matches[1:]):
    name = start[1]
    if name in DECLARATIONS:
        sections[name] = source[start.start():end.start()].replace("private lemma ", "lemma ", 1).strip()
assert set(sections) == set(DECLARATIONS)
target = (STAGE / "id.txt").read_text().strip() + ".R1"
target_module = "OMAReductions.R_" + re.sub(r"[^A-Za-z0-9]", "_", target)
header = (
    f"import {target_module}\n\n"
    "/-! Forest estimates from PR #71556, pinned at "
    "9eddc3861ee91327e626757fae7f6d72a03b8765. -/\n\n"
    "namespace SepticNine\n\nopen Finset\n"
)
body = "\n\n".join(sections.values())
(STAGE / "ForestFoundations.lean").write_text(f"{header}\n{body}\n\nend SepticNine\n")
