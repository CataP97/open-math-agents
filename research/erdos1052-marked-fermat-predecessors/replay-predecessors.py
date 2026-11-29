"""Check every seed, predecessor edge and Pocklington witness independently."""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

here=Path(__file__).resolve().parent


@cache
def prime_certificate(p, token):
    row=all_tables[token][str(p)]
    if row.get("direct"):
        assert 2<=p<100000 and all(p%d for d in range(2,isqrt(p)+1))
        return True
    factors=row["factors"]
    a=row["base"]
    assert factors and len(factors)==len(row["residues"])
    assert len(factors)==len({q for q,_ in factors}) and all(0<k and q<p for q,k in factors)
    product=prod(q**k for q,k in factors)
    assert product**2>p and (p-1)%product==0
    assert pow(a,p-1,p)==1
    for (q,k),residue in zip(factors,row["residues"],strict=True):
        assert prime_certificate(q,token)
        assert residue==pow(a,(p-1)//q,p) and gcd(residue-1,p)==1
    return True


def proved_prime(p):
    for name,table in all_tables.items():
        if str(p) in table:
            return prime_certificate(p,name)
    raise ValueError(f"Missing prime certificate for {p}")


all_tables={n:json.loads((here/n).read_text()) for n in (
    "predecessor-primes.json","large-predecessor-primes.json"
)}
graphs=json.loads((here/"predecessor-graphs.json").read_text())
for name,table in all_tables.items():
    for p in table:
        assert prime_certificate(int(p),name)
stats={}
for a,row in graphs.items():
    S=row["seed"]
    assert prod(S)==2**int(a)+1 and all(proved_prime(q) for q in S)
    checked=set()
    candidates=[(z,q) for z in S if z%24==17 for q in S if 4*z-1<=q]
    for z,q in candidates:
        todo=[q]
        while todo:
            v=todo.pop()
            if v in checked:
                continue
            checked.add(v)
            assert (v+1)%z
            factors=row["plus_one"][str(v)]
            assert prod(factors)==v+1
            for d in factors:
                if d>=4*z-1:
                    assert d<v and proved_prime(d)
                    todo.append(d)
    assert sorted(row["plus_one"])==sorted(map(str,checked))
    stats[a]={"seed_factors":len(S),"pairs_after_cutoff":len(candidates),
              "predecessor_vertices":len(checked)}
report={"branches":stats,"primality_certificates":sum(map(len,all_tables.values()))}
print(json.dumps(report,indent=2))
