#!/usr/bin/env python3
"""Enumerate discriminant roots, primitive directions, and form automorphisms."""

from collections import defaultdict
from itertools import product
import json
from math import gcd, isqrt, lcm
from random import Random

FORMS = ((1,0,1), (1,1,1), (1,1,2), (2,-1,3), (3,2,4), (2,3,2), (4,-4,5), (3,3,6))


def tau(n):
    return sum(1 + (d*d != n) for d in range(1,isqrt(n)+1) if n % d == 0)


def check_roots(n, a):
    roots = [u for u in range(n) if (u*u+a)%n == 0]
    if roots:
        anchor = roots[0]
        codes = set()
        for u in roots:
            d = gcd(n, u-anchor)
            q = n//d
            assert (u+anchor)%q == 0
            offset = u//lcm(d,q)
            assert offset < gcd(d,q) and 2*a%gcd(d,q) == 0
            codes.add((d,offset))
        assert len(codes) == len(roots) <= 2*a*tau(n)
    return len(roots)


def form_value(form, p):
    a,b,c = form
    x,y = p
    return a*x*x+b*x*y+c*y*y


def polarization(form, p, q):
    return form_value(form,(p[0]+q[0],p[1]+q[1]))-form_value(form,p)-form_value(form,q)


def discriminant(form):
    a,b,c = form
    return 4*a*c-b*b


def representations(form, m):
    a,b,_ = form
    disc = discriminant(form)
    for y in range(-isqrt(4*a*m//disc),isqrt(4*a*m//disc)+1):
        rem = 4*a*m-disc*y*y
        root = isqrt(rem)
        if root*root != rem:
            continue
        for u in {-root,root}:
            x,r = divmod(u-b*y,2*a)
            if r == 0:
                assert form_value(form,(x,y)) == m
                yield x,y


def det(p,q):
    return p[0]*q[1]-p[1]*q[0]


def extended(a,b):
    if b == 0:
        return (1 if a>0 else -1),0
    q,r = divmod(a,b)
    x,y = extended(b,r)
    return y,x-q*y


def second(form,p,m):
    e,f = extended(*p)
    q = -f,e
    assert det(p,q) == 1
    shift,b = divmod(polarization(form,p,q),2*m)
    q = (q[0]-shift*p[0],q[1]-shift*p[1])
    return q,b


def check_form(form):
    a,b,c = form
    delta = discriminant(form)
    autos = {(p,q) for p,q in product(representations(form,a),representations(form,c))
             if det(p,q) == 1 and polarization(form,p,q) == b}
    assert ((1,0),(0,1)) in autos
    directions = 0
    largest_fiber = 0
    for m in range(1,481):
        fibers = defaultdict(list)
        for p in representations(form,m):
            if gcd(*p) != 1:
                continue
            q,residue = second(form,p,m)
            assert det(p,q) == 1 and polarization(form,p,q) == residue
            assert (residue*residue+delta) % (4*m) == 0 and 0 <= residue < 2*m
            fibers[residue].append((p,q))
            directions += 1
        for group in fibers.values():
            anchor,comp = group[0]
            codes = set()
            for p,q in group:
                def transform(v):
                    s,t = det(v,comp),det(anchor,v)
                    return s*p[0]+t*q[0],s*p[1]+t*q[1]
                tag = transform((1,0)),transform((0,1))
                assert tag in autos and transform(anchor) == p
                codes.add(tag)
            assert len(codes) == len(group)
            largest_fiber = max(largest_fiber,len(codes))
        assert sum(map(len,fibers.values())) <= 2*delta*tau(4*m)*len(autos)
    return {"form":form, "properAutomorphisms":len(autos), "primitiveDirections":directions,
            "largestFiber":largest_fiber}


def main():
    parameters = tuple(product(range(1,257),(1,2,3,4,5,7,8,12,16,23,27,32,64,67,96,144,180,256)))
    rng = Random(101)
    stress = tuple((rng.randrange(1,2049),rng.randrange(1,501)) for _ in range(384))
    roots = sum(check_roots(n,a) for n,a in (*parameters,*stress))
    print(json.dumps({"moduliAndDiscriminants":len(parameters)+len(stress),
                      "squareRootsChecked":roots,"normsPerForm":480,
                      "forms":[check_form(f) for f in FORMS]},indent=2))


if __name__ == "__main__":
    main()
