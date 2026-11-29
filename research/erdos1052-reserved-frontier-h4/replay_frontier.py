"""Replay the generated Boolean checkpoints with exact integer arithmetic."""
from functools import cache
import json
from math import gcd, prod
from pathlib import Path
import re
import sys

SMALL=(3,5,7,11,13,17,19,23,29,31,37,41,43,47)
W=2**512
A=17169973579350260
B=17099604835172352
SIEVE=prod(SMALL)


@cache
def products(limit, xs):
    result={1}
    for a in xs:
        result |= {a*x for x in result if a*x<=limit}
    return result


@cache
def composites(v):
    if (v>47 and gcd(v,SIEVE)>1) or (v<=47 and any(0<v and t<v and v%t==0 for t in SMALL)):
        return True
    return 1<v<2**64 and (pow(2,v-1,v)!=1%v or (3<v and pow(3,v-1,v)!=1%v))


@cache
def state(xs):
    opened=tuple(t for t in xs if t!=61 and all((u+1)%t for u in xs))
    shifted=prod(v+1 for v in xs)
    raw=prod(xs)
    remaining=next(k for k in range(4,0,-1) if shifted*3**k % 3**5 != 0) if shifted%3**4 else 0
    return opened,shifted,raw,remaining


def too_light(o,s,p,t,n):
    power=len(o)+t
    return n>=5 and (W+1)*A*s*(n+1)**(power+1) < 2*W*B*p*(n-1)**power*(n-3)


def candidates(o,s,n):
    for j in range(5):
        d=3**j
        if s*d%3**5==0:
            continue
        for h in products(n//d,o):
            v=d*h*(1<<max(1,(n//(d*h)).bit_length()))-1
            if v+1 < 2*n:
                yield v


def run(path):
    data=Path(path).read_text()
    chapters=re.findall(r"^namespace OMA.FiveLargeRootFrontier\.(\w+)\n(.*?)"
                        r"^end OMA.FiveLargeRootFrontier\.\1\b",
                        data,flags=re.M|re.S)
    result=[]
    for chapter,text in chapters:
        lists={key:tuple(int(n) for n in ns.split(',') if n.strip()) for key,ns in re.findall(
            r"^def (x\w+|yInitial|required) : List ℕ := \[([^\]]*)\]",text,re.M)}
        chunks=re.findall(r"^theorem c(\d+) : multi \[([^\]]*)\] yInitial (required )?1000 (x\w+) (\d+)",
                          text,re.M)
        assert chunks and lists["yInitial"]
        excluded=set(lists["yInitial"])
        recorded=[]
        for label,holes,use_required,root,floor in chunks:
            checkpoint={ (lists[x],int(n)) for x,n in re.findall(r"\((x\d+),(\d+)\)",holes) }
            need=set(lists.get("required",())) if use_required else set()
            calls=0

            def verify(xs,n,left):
                nonlocal calls
                calls+=1
                if left==0:
                    return False
                if any(q<n and q not in xs for q in need):
                    return True
                o,s,p,t=state(xs)
                if 2*243*p<=244*s or too_light(o,s,p,t,n) or (xs,n) in checkpoint:
                    return True
                for q in candidates(o,s,n):
                    if q==0 or q in xs or q in excluded or composites(q) or too_light(o,s,p,t,q):
                        continue
                    if not verify((q,*xs),q+1,left-1):
                        return False
                return verify(xs,2*n-1,left-1)

            assert verify(lists[root],int(floor),1000),(chapter,label,root,floor)
            recorded.append((label,calls))
        result.append({"branch":chapter,"certificates":len(recorded),"visits":sum(n for _,n in recorded),
                       "largest":max(recorded,key=lambda row:row[1])})
    assert result
    return result


if __name__=="__main__":
    print(json.dumps({Path(p).stem:run(p) for p in sys.argv[1:]},indent=2))
