"""Replay the rounded integer envelope alongside the exact rational certificate."""
from functools import cache
from math import gcd,prod
from pathlib import Path
import json
import re

here=Path(__file__).resolve().parent
modfile=here/"replay-row47-all.py"
import importlib.util
spec=importlib.util.spec_from_file_location("row47",modfile)
data=importlib.util.module_from_spec(spec)
spec.loader.exec_module(data)

src=(here/"IntegerPath.lean").read_text()
nums=re.search(r"sieveDivisors : List ℕ :=\s*\[([^\]]+)\]",src).group(1)
sieve=tuple(map(int,nums.split(",")))
assert sieve==tuple(p for p in range(2,198) if data.prime(p))
primorial=prod(sieve)
scale=10**9
assert f"def scale : ℕ := {scale}" in src
allowed=re.search(r"vettedMultipliers : List ℕ := \[([^\]]+)\]",src).group(1)
multipliers=tuple(map(int,allowed.split(",")))
assert multipliers==tuple(m for m in range(2,94,2) if 81%data.strip(m,2)[0]==0)


def up(n,d):
    assert d>0
    return (n+d-1)//d


@cache
def bound(b,d,r):
    if d==0 or 20000<=r:
        return up(2*scale,r-1)
    hi=up(2*scale,94*r-2)
    for m in multipliers:
        t=m*r-1
        odd,_=data.strip(m,2)
        if t in data.EXCLUDED or (t<20000 and (3**b)%odd):
            continue
        if (t<=197 and not data.prime(t)) or (t>197 and gcd(t,primorial)!=1):
            continue
        hi=max(hi,bound(b,d-1,t))
    return up(scale,r+1)+hi


exact=data.check(here/"PathProfileData.lean")
table=data.read_table(here/"PathProfileData.lean")
margins=[(1000*w-bound(b,3,r),r,b) for r,S in table.items() for b,w in enumerate(S)]
smallest=min(margins)
assert smallest[0]>=0
print(json.dumps({"profile_replay":exact,"integer_entries":len(margins),
    "minimum_integer_slack":smallest[0],"minimum_entry":{"r":smallest[1],"budget":smallest[2]},
    "sieve_up_to":197},indent=2))
