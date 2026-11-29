"""Audit the modular data and successor contradictions independently."""

import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
OLD = {
    17: {"core": {2,4,8,16,32,64,128,8192},
         "binary": {44,100,220,236,244,260,308,340,452,500,580,76,116,164,268,284}},
    257: {"core": {2,4,8,16,32,256,512,2048,16384},
          "binary": {200,232,280,392,424,520,728,760,904,920,968,1000,1304,1496,1528,56,296,536}},
}


def is_prime(n):
    return n > 1 and all(n % d for d in range(2,isqrt(n)+1))


def main():
    counts = {}
    hits = {}
    power_checks = 0
    for kind,file in [("core","core-scan-final.json"),("binary","binary-scan.json")]:
        for ztxt,rows in json.loads((HERE/file).read_text()).items():
            z = int(ztxt)
            source = z if kind == "core" else 2
            values = []
            for row in rows:
                certificate = row["certificate"]
                if certificate is None:
                    continue
                d = 1<<row["level"] if kind == "core" else row["exponent"]
                values.append(d)
                paths = certificate["paths"]
                mode = certificate["kind"]
                target = paths[0][-1]
                assert target not in (2,z) and is_prime(target)
                if mode == "root-square":
                    assert len(paths)==1 and paths[0] == [source,target]
                elif mode == "square":
                    assert (paths[0][-2]+1) % target**2 == 0
                else:
                    assert mode=="collision" and len(paths)==2
                    assert paths[0][-1]==paths[1][-1] and paths[0][-2]!=paths[1][-2]
                for route in paths:
                    assert all(is_prime(q) and q not in (2,z) for q in route[1:])
                    if route[0] == source:
                        q = route[1]
                        m = q*q if mode == "root-square" else q
                        assert pow(source,d,m) == m-1
                        for odd in range(1,64,2):
                            assert pow(source,d*odd,m) == m-1
                            power_checks += 1
                    else:
                        assert route == [5,3]
                    assert all((q+1)%p == 0 for q,p in zip(route[1:],route[2:]))
            fresh = [d for d in values if d not in OLD[z][kind]]
            counts[z,kind] = len(values),len(fresh)
            hits[z,kind] = fresh
    for z in (17,257):
        for kind in ("core","binary"):
            print(z,kind,counts[z,kind],"new",hits[z,kind])
    print(power_checks,"modular checks across odd multiples")


if __name__ == "__main__":
    main()
