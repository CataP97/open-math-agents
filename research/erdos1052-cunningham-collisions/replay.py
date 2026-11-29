"""Independently check the Pocklington, path and finite-range data."""
from collections import Counter
from functools import cache
import hashlib
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


@cache
def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def relevant_earlier_guards():
    pin = json.loads((HERE/"earlier-reduction-pin.json").read_text())
    if len(sys.argv)>1:
        high = Path(sys.argv[1]).read_bytes()
    else:
        url = f"https://raw.githubusercontent.com/{pin['repository']}/{pin['revision']}/{pin['path']}"
        high = subprocess.check_output(["curl","--fail","--silent","--show-error","--max-time","30",url])
    assert hashlib.sha256(high).hexdigest() == pin["sha256"]
    target = high.decode().split("def H2",1)[1].split("-- Section",1)[0]
    small = set(map(int, re.search(r"d ∉ \(\{([^}]+)",target).group(1).split(", ")))
    group = target.split("(∀ k ∈",1)[1].split(": Finset ℕ),",1)[0]
    classes = {int(d) for d in re.findall(r"\b[0-9]+\b",group)}
    assert "padicValNat 2 n % 802 ≠ 401" in target
    return small, classes


def main():
    certificates = json.loads((HERE/"primes.json").read_text())
    cases = json.loads((HERE/"cases.json").read_text())
    intervals = json.loads((HERE/"short-range.json").read_text())
    known = set()
    for record in certificates:
        n, data, base = (record[key] for key in ("prime","factors","base"))
        assert n not in known
        assert all(q in known or (q<=100000 and trial_prime(q)) for q,e in data)
        assert all(e>0 for _,e in data)
        divisor = prod(q**e for q,e in data)
        assert (n-1)%divisor == 0 and n < divisor*divisor
        assert pow(base,n-1,n)==1
        assert all(gcd(pow(base,(n-1)//q,n)-1,n)==1 for q,e in data)
        known.add(n)

    root_checks = 0
    for case in cases:
        d, kind, target, paths = (case[k] for k in ("d","kind","target","paths"))
        assert d % 2 == 1 and d > 0
        assert target in known or (target<=100000 and trial_prime(target))
        for path in paths:
            assert all(p>3 and (p in known or (p<=100000 and trial_prime(p))) for p in path)
            root = path[0]
            if (3**11+1)%root:
                assert (2**d+1)%root == 0
                for multiple in (1,3,9,257):
                    assert (pow(2,d*multiple,root)+1)%root == 0
                    root_checks += 1
            assert all((p+1)%q==0 for p,q in zip(path,path[1:]))
        parent = paths[0][-1]
        assert (parent+1)%target == 0
        if kind=="square":
            assert len(paths)==1 and (parent+1)%(target**2)==0
        elif kind=="core":
            assert (3**11+1)%target==0
        else:
            assert kind=="collision"
            second = paths[1][-1]
            assert parent!=second and (second+1)%target==0
    allowed, earlier = relevant_earlier_guards()
    assert set(intervals["smallAllowed"])==allowed
    used = set(intervals["earlierExplicitClasses"])
    assert used <= earlier
    divisors = {269,353,409} | {c["d"] for c in cases}
    assert len(divisors)==len(cases)+3
    exponents = list(range(265,1433,8))
    assert len(exponents)==len(intervals["witnesses"])==146
    for a,d in zip(exponents,intervals["witnesses"]):
        assert a%(2*d)==d
        assert (1<=d<=400 and d not in allowed) or d==401 or d in used or d in divisors
    assert not any(1433%(2*d)==d for d in divisors | earlier | {401} | (set(range(1,401))-allowed))
    print(json.dumps({"newClasses":len(cases),"totalExcludedClasses":len(divisors),
                      "certifiedPrimes":len(known),"pathChecks":root_checks,
                      "explicitRangeChecks":len(exponents),
                      "obstructions":dict(Counter(c["kind"] for c in cases))},indent=2))


if __name__ == "__main__":
    main()
