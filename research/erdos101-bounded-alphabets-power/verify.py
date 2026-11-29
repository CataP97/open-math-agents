"""Rebuild the certificate package in an isolated directory."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent


def command(args, cwd=None):
    result=subprocess.run(args,cwd=cwd,check=False,text=True,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(result.stdout)
        result.check_returncode()
    return result.stdout


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--fc",required=True,type=Path)
    opts=parser.parse_args()
    pins=json.loads((ROOT/"verification.json").read_text())
    for name,digest in pins["sources"].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    fc=opts.fc.resolve()
    assert command(["git","rev-parse","HEAD"],fc).strip()==pins["formal_conjectures"]
    assert command(["git","rev-parse","HEAD"],fc/".lake/packages/mathlib").strip()==pins["mathlib"]
    assert f"version {pins['lean']}," in command(["lake","env","lean","--version"],fc)
    audit={}
    with tempfile.TemporaryDirectory(prefix="erdos101-bounded-alphabet-") as d:
        build=Path(d).resolve()
        for name,theorems in pins["modules"].items():
            src=build/name
            src.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(ROOT/name,src)
            output=command(["lake","env","bash","-c",
                'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -j1 --root="$1" -o "$2" "$3"',
                "_",str(build),str(src.with_suffix(".olean")),str(src)],fc)
            for theorem in theorems:
                match=re.search(r"'"+re.escape(theorem)+r"' depends on axioms: \[([^]]*)\]",output)
                assert match, (name,theorem)
                axioms=tuple(sorted(x.strip() for x in match[1].split(",") if x.strip()))
                assert set(axioms) <= set(pins["axioms"]),(theorem,axioms)
                audit[theorem]=axioms
    replay=json.loads(command([sys.executable,str(ROOT/"replay.py")]))
    assert replay==pins["arithmetic"]
    print(json.dumps({"audited_theorems":len(audit),"arithmetic":replay},indent=2))


if __name__=="__main__":
    main()
