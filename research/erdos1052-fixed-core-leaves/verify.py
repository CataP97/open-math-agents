"""Compare terminal charges and tail bounds with exact finite arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from random import Random


def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d += 1
    if n > 1:
        out[n] += 1
    return out


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def oddpart(n):
    return n // (n & -n)


def prime_exponents(upper):
    log = (upper+1).bit_length()-1
    return sum(is_prime(k) for k in range(2, log+1))


def synthetic_balance(s):
    v = Counter()
    for q in s:
        v.update(factor(q+1))
    if any(v[p] > 1 for p in s):
        return None
    a = max(5, v[2]-1)
    cf = {p:max(e,2) for p, e in v.items() if p != 2 and p not in s}
    c = prod(p**e for p,e in cf.items())
    rhs = 2**(a+1)*c*prod(s)
    d = prod(q+1 for q in s)
    assert rhs % d == 0
    return a,c,rhs//d,sum(cf.values())


def verify(s, a, c, u, omega):
    assert u*prod(q+1 for q in s) == 2**(a+1)*c*prod(s)
    assert all(is_prime(p) and p != 2 and c % p for p in s)
    children = {q:[p for p in s if (q+1) % p == 0] for q in s}
    parents = Counter(p for group in children.values() for p in group)
    assert all(m <= 1 for m in parents.values())
    assert all(2*(p-1) <= q-1 for q, group in children.items() for p in group)
    leaf = {}
    for q in sorted(s):
        leaf[q] = leaf[min(children[q])] if children[q] else q
    terminals = {q for q,group in children.items() if not group}
    assert c % prod(oddpart(q+1) for q in terminals) == 0
    assert sum(oddpart(q+1) != 1 for q in terminals) <= omega
    branch_checks = 0
    nonempty_merges = 0
    for A in [1,2,3,4,7,10,16,21,30,48,64,96,128,192]:
        block = [q for q in s if A < q <= 2*A]
        bound = prime_exponents(2*A) + omega
        assert len(set(leaf[q] for q in block)) == len(block)
        assert len(block) <= bound
        tail = sum((Fraction(1,q) for q in s if A < q), start=Fraction(0))
        assert tail <= Fraction(2*(bound+1),A)
        for D in [1,3,5,7,11,19,47]:
            merges = [q for q in block if len(children[q]) == 2
                      and min(children[q]) >= D
                      and oddpart(q+1) == prod(children[q])]
            leaves = [leaf[p] for q in merges for p in children[q]]
            cap = (2*A+1)//(2*D)
            assert all(p <= cap for p in leaves) and len(leaves) == len(set(leaves))
            assert 2*len(merges) <= prime_exponents(cap)+omega
            branch_checks += 1
            nonempty_merges += bool(merges)
    return branch_checks,nonempty_merges


def main():
    small = [p for p in range(3,32) if is_prime(p)]
    big = [p for p in range(3,163) if is_prime(p)]
    randomized = Random(1052)
    families = (tuple(s) for k in range(len(small)+1) for s in combinations(small,k))
    models = [((3,7,41), synthetic_balance((3,7,41)))]
    models.extend((s, synthetic_balance(s)) for s in families)
    for _ in range(1024):
        s = tuple(randomized.sample(big, randomized.randrange(1,13)))
        models.append((s, synthetic_balance(s)))
    for n in [6,60,90,87360,146361946186458562560000]:
        nf = factor(n)
        s = tuple(p for p,e in nf.items() if p != 2 and e == 1)
        cf = {p:e for p,e in nf.items() if p != 2 and e >= 2}
        c = prod(p**e for p,e in cf.items())
        u = (2**nf[2]+1)*prod(p**e+1 for p,e in cf.items())
        models.append((s,(nf[2],c,u,sum(cf.values()))))
    count = checks = nonempty = 0
    for s, data in models:
        if data is None:
            continue
        total, hits = verify(s,*data)
        count += 1
        checks += total
        nonempty += hits
    print(f"{count} exact balances, {14*count} shells and reciprocal tails, "
          f"{checks} semiprime checks ({nonempty} with a merge)")


if __name__ == "__main__":
    main()
