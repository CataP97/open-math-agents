#!/usr/bin/env python3
"""Rebuild the public definitions and the adapter in a clean source directory."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

OPENAI_MATH = "3344da59991ed94f9ba711217b29c1d760badfa6"
FORMAL_CONJECTURES = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PUBLIC_FILES = {
    "OAI/Combinatorics/Progressions/Model.lean":
        "35a9de981b6ca7c218f86848167e3c369d37474653f966a2c716bf822ff2101e",
    "OAI/Combinatorics/Progressions/Results/Basic.lean":
        "adcc0fdbfb9b3dd1c9f34f2f5edcab9f0b541b0153796329456d72fd89bcd4ba",
}
ADAPTER = ("ExtremalIdentification.lean", "CofinalDensity.lean", "LowerVariant.lean")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",
                    re.M | re.S)


def main():
    base = Path(__file__).resolve().parent
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    assert "version 4.33.1," in version, version
    for checkout, pin in ((Path.cwd(), FORMAL_CONJECTURES),
                          (Path.cwd() / ".lake/packages/mathlib", MATHLIB)):
        actual = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"],
                                         text=True).strip()
        assert actual == pin, (checkout, actual, pin)
    manifest = {"lean": version, "openaiMathPin": OPENAI_MATH,
                "formalConjecturesPin": FORMAL_CONJECTURES, "mathlibPin": MATHLIB,
                "modules": {}, "audits": {}}
    with TemporaryDirectory(prefix="erdos142-quantitative-") as temp:
        work = Path(temp)
        env = dict(os.environ, LEAN_NUM_THREADS="1")
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [temp, env.get("LEAN_PATH")]))
        for filename, expected in PUBLIC_FILES.items():
            url = f"https://raw.githubusercontent.com/openai/math/{OPENAI_MATH}/lean/{filename}"
            raw = subprocess.check_output(
                ["curl", "--fail", "--silent", "--show-error", "--location", "--max-time", "30", url])
            assert hashlib.sha256(raw).hexdigest() == expected, filename
            dest = work / filename
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
        for filename in ADAPTER:
            shutil.copyfile(base / filename, work / filename)
        for filename in (*PUBLIC_FILES, *ADAPTER):
            dest = work / filename
            raw = dest.read_bytes()
            manifest["modules"][filename] = hashlib.sha256(raw).hexdigest()
            proc = subprocess.run(
                ["lean", "-j1", "--root=" + temp, "-o", str(dest.with_suffix(".olean")), str(dest)],
                cwd=work, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            assert not proc.returncode, (filename, proc.stdout)
            assert not re.search(r"(?:error|warning)(?:\([^)]*\))?:", proc.stdout), proc.stdout
            expected = set(re.findall(r"^#print axioms ([\w.]+)", raw.decode(), re.M))
            observed = {
                name: sorted(item.strip() for item in (axioms or "").split(",") if item.strip())
                for name, axioms in AXIOMS.findall(proc.stdout)
            }
            assert observed.keys() == expected, (filename, observed, expected)
            assert all(set(axioms) <= ALLOWED for axioms in observed.values())
            manifest["audits"].update(observed)
    print(json.dumps(manifest, indent=2))


if __name__ == "__main__":
    main()
