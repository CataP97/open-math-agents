"""Integer factorization, carry counting, and Lucas certificate generation."""
from collections import Counter
from functools import cache
from math import gcd, prod
import random

N = 70020105129170771310930252
SMALL = (2,3,5,7,11,13,17,19,23,29,31,37)
RNG = random.Random(396)


def probably_prime(n):
    for p in SMALL:
        if n % p == 0:
            return n == p
    d = n - 1
    powers_two = 0
    while d % 2 == 0:
        d //= 2
        powers_two += 1
    bases = SMALL + (325,9375,28178,450775,9780504,1795265022)
    for a in bases:
        if a % n == 0:
            continue
        r = pow(a,d,n)
        if r in (1,n-1):
            continue
        for _ in range(powers_two-1):
            r = r*r % n
            if r == n-1:
                break
        else:
            return False
    return True


def find_divisor(n):
    for p in SMALL:
        if n % p == 0:
            return p
    while True:
        y,c = RNG.randrange(2,n),RNG.randrange(1,n)
        g = r = 1
        while g == 1 and r <= 4_194_304:
            x = y
            for _ in range(r):
                y = (y*y+c)%n
            for j in range(0,r,128):
                fallback = y
                q = 1
                for _ in range(min(128,r-j)):
                    y = (y*y+c)%n
                    q = q*abs(x-y)%n
                g = gcd(q,n)
                if g > 1:
                    break
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                fallback = (fallback*fallback+c)%n
                g = gcd(abs(x-fallback),n)
        if 1 < g < n:
            return g


@cache
def factor(n):
    if n == 1:
        return ()
    if probably_prime(n):
        return (n,)
    d = find_divisor(n)
    return tuple(sorted(factor(d)+factor(n//d)))


def v_factorial(p,n):
    result = 0
    while n:
        n //= p
        result += n
    return result


def carry_count(p,n):
    pending = total = 0
    while n:
        n, digit = divmod(n,p)
        pending = (2*digit+pending)//p
        total += pending
    return total


def cutoff(p,n):
    level = 1
    while p**level <= 2*n:
        level += 1
    return level


@cache
def lucas(p):
    if p <= 200:
        return None
    rows = list(Counter(factor(p-1)).items())
    assert prod(q**e for q,e in rows) == p-1
    candidate = next(a for a in range(2,20000) if pow(a,p-1,p)==1 and
                     all(pow(a,(p-1)//q,p)!=1 for q,_ in rows))
    for q,_ in rows:
        lucas(q)
    return {"p":p,"base":candidate,"factors":rows}
