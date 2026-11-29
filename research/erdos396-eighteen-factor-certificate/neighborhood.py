"""Search the 19-term windows in a bounded neighborhood of the endpoint."""
from collections import Counter
from make_certificate import N, factor, carry_count, v_factorial, cutoff
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
RADIUS = 32
WIDTH = 19


def main():
    terms = {n: Counter(factor(n)) for n in range(N-RADIUS-WIDTH+1,N+RADIUS+1)}
    pools = {}
    for n in range(N-RADIUS,N+RADIUS+1):
        supply = Counter(p for i in range(WIDTH) for p in factor(n-i))
        failures = set()
        for p,e in supply.items():
            c = carry_count(p,n)
            assert c == v_factorial(p,2*n)-2*v_factorial(p,n)
            if c < e:
                failures.add(p)
        pools[n] = failures
    passed = [n for n in sorted(pools) if not pools[n]]
    chosen = {}
    todo = {n for n in pools if pools[n]}
    while todo:
        popularity = Counter(p for n in todo for p in pools[n])
        p = min(popularity,key=lambda candidate:(-popularity[candidate],candidate))
        covered = sorted(n for n in todo if p in pools[n])
        for n in covered:
            demand = sum(terms[n-i][p] for i in range(WIDTH))
            chosen[n] = {"n":n,"p":p,"demand":demand,"carry":carry_count(p,n),
                         "cutoff":cutoff(p,n)}
        todo.difference_update(covered)
    result = {"radius":RADIUS,"width":WIDTH,"possible":passed,
              "failures":[chosen[n] for n in sorted(chosen)]}
    (ROOT/"neighborhood.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"checked":len(pools),"possible":passed,
                      "blockingPrimes":len({r["p"] for r in chosen.values()})}))


if __name__ == "__main__":
    main()
