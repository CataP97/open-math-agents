"""Check the finite-field classification and both changes of variables."""

from fractions import Fraction
from itertools import product
from math import comb, isqrt
from random import Random


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def all_fibers(p):
    outputs = {(a, b): set() for a, b in product(range(p), repeat=2)}
    for u, v, w in product(range(p), repeat=3):
        outputs[(v+w-u*u) % p, u*(w-v) % p].add(v*w % p)
    return outputs


def formula_fibers(p, a, b):
    squares = {u*u % p for u in range(1, p)}
    inv_four = pow(4, -1, p)
    if b:
        return {((a+s)**2-b*b*pow(s, -1, p))*inv_four % p for s in squares}
    return ({(a*a-s)*inv_four % p for s in squares | {0}}
            | {(a+s)**2*inv_four % p for s in squares})


def convolve(f, g):
    return [sum(f[i]*g[k-i] for i in range(len(f)) if 0 <= k-i < len(g))
            for k in range(len(f)+len(g)-1)]


def compose_linear(coefficients, slope, constant):
    return [sum(coefficients[i]*comb(i, j)*slope**j*constant**(i-j)
                for i in range(j, len(coefficients)))
            for j in range(len(coefficients))]


def check_normalization(left, right):
    e, c, b, a, lead = convolve(left, right)
    monic = [Fraction(lead**3*v, lead**i) for i, v in enumerate([e,c,b,a,lead])]
    direct = [256*v for v in compose_linear(monic, Fraction(1,4), Fraction(-a,4))]
    predicted = [
        256*lead**3*e - 64*lead**2*c*a + 16*lead*b*a*a - 3*a**4,
        64*lead**2*c - 32*a*lead*b + 8*a**3,
        16*lead*b - 6*a*a,
        0,
        1,
    ]
    assert direct == predicted
    transformed_factors = []
    for f in (left, right):
        monic_factor = [Fraction(lead**(2-i)*v, f[2]) for i, v in enumerate(f)]
        normalized = [16*v for v in compose_linear(
            monic_factor, Fraction(1,4), Fraction(-a,4))]
        assert all(v.denominator == 1 for v in normalized)
        transformed_factors.append(normalized)
    assert convolve(*transformed_factors) == predicted


def main():
    pairs = 0
    triples = 0
    for p in range(3, 68):
        if not is_prime(p):
            continue
        outputs = all_fibers(p)
        expected = [(0,0)] if p % 4 == 3 else []
        assert [(a,b) for (a,b), values in outputs.items() if len(values) == p] == expected
        for (a,b), values in outputs.items():
            assert formula_fibers(p,a,b) == values
            pairs += 1
        triples += p**3

    sharp = all_fibers(5)[1,0]
    assert sharp == {0,1,3,4}
    rng = Random(396)
    for _ in range(512):
        polys = [tuple(rng.randrange(-20,21) for _ in range(2)) +
                 (rng.choice([n for n in range(-20,21) if n]),)
                 for _ in range(2)]
        check_normalization(*polys)
    print(f"{pairs} coefficient pairs, {triples} factor triples, "
          "512 rational normalizations, sharp four-fiber example modulo 5")


if __name__ == "__main__":
    main()
