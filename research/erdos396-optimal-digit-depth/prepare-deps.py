"""Extract the pinned merged reductions and give the two digit proofs distinct names."""
import argparse
import hashlib
from pathlib import Path
import subprocess


UPSTREAM = "843984aab214b6feaebc7e47c6ea32eebdccdc67"
SOURCES = {
    "reductions/Erdos396.erdos_396.R2.lean": (
        "OMAReductions/R_Erdos396_erdos_396_R2.lean",
        "e5bf807c157684101e918f41a4918ef0e6bb3d2f136e38522c937051eeeca0e9",
    ),
    "reductions/Erdos396.erdos_396.R5.lean": (
        "OMAReductions/R_Erdos396_erdos_396_R5.lean",
        "662bd0b65afe055682b41a16e803b994cf140729152bb29c86fe240869d6de6e",
    ),
    "proofs/Erdos396.erdos_396.R5.H1.lean": (
        "DigitH1.lean",
        "b5854eb931e1a9de16826a162fdb1cc56fe09fb7976eef07e1585248ba86d0ad",
    ),
    "proofs/Erdos396.erdos_396.R5.H2.lean": (
        "DigitH2.lean",
        "4df605cecb0f5ddbaaefd5f052a473dd1201f8d964b53a1475da9387b19668b3",
    ),
}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkout", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    for path, (target, digest) in SOURCES.items():
        data = subprocess.check_output(
            ["git", "-C", str(args.checkout), "show", f"{UPSTREAM}:{path}"]
        )
        assert hashlib.sha256(data).hexdigest() == digest, path
        output = args.destination / target
        output.parent.mkdir(parents=True, exist_ok=True)
        if target.startswith("DigitH"):
            name = f"Erdos396DigitOptimal.project{target.removeprefix('Digit').removesuffix('.lean')}"
            old = b"theorem OMA.solution :"
            assert data.count(old) == 1
            data = data.replace(old, f"theorem _root_.{name} :".encode(), 1)
            data += f"\n#print axioms {name}\n".encode()
        output.write_bytes(data)


if __name__ == "__main__":
    main()
