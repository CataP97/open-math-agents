"""Compare the checked index with the original arithmetic on every H3 call."""
from bisect import bisect_left
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import re
import replay_frontier as backend

here=Path(__file__).resolve().parent
source=(here/"ExactH3.lean").read_text()
index=source.split("def verifiedComposites : CompositeIndex :=",1)[1].split("set_option",1)[0]
entries=sorted(map(int,re.findall(r"\.node (\d+)",index)))
base=backend.composites
assert len(entries)==len(set(entries)) and all(base(v) for v in entries)
calls=0

def compare(v):
    global calls
    calls+=1
    quick=(v>47 and gcd(v,backend.SIEVE)>1) or (v<=47 and
      any(0<v and t<v and v%t==0 for t in backend.SMALL))
    i=bisect_left(entries,v)
    memo=quick or (i<len(entries) and entries[i]==v)
    assert memo==base(v),v
    return memo

backend.composites=compare
src=source.replace("memoMulti verifiedComposites","multi")
with TemporaryDirectory(prefix="oma-h3-replay-") as d:
    p=Path(d)/"H3.lean"
    p.write_text(src)
    result=backend.run(p)
print(json.dumps({"memo_entries":len(entries),"calls_compared":calls,
                  "certificates":sum(x["certificates"] for x in result),
                  "visits":sum(x["visits"] for x in result)},sort_keys=True,indent=2))
