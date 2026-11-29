#!/usr/bin/env python3
"""Switch generated prefix proofs to the kernel-checked byte-table witness."""

import argparse
from pathlib import Path
import re


def switch_prefix_checker(path):
    source = path.read_text()
    assert source.startswith("import Kernel")
    count = source.count("  apply replay_prefix ")
    assert count and count == len(re.findall(r"^#print axioms ", source, re.M))
    header, rest = source.split("\n", 1)
    path.write_text(
        header + "\nimport FastByteCoverage\n" + rest.replace("  apply replay_prefix ", "  apply replay_byte_prefix ")
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module_directory", type=Path)
    args = parser.parse_args()
    modules = sorted(args.module_directory.glob("Kernel*S6Part*.lean"))
    assert modules
    for path in modules:
        switch_prefix_checker(path)
    print(len(modules))


if __name__ == "__main__":
    main()
