#!/usr/bin/env python3
"""Independently check the rational constants and the finite growth argument."""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
import json


def explicit_constants():
    denominator_bits = 0
    for B in range(257):
        limit = max(1, B * B)
        rounds = max(0, B.bit_length() - 1) + 3
        assert 2**rounds > 3 * B and (B == 0 or 2**rounds <= 8 * B)
        start = Fraction(1, 2 * limit * (3 * limit)**5)
        threshold = start
        for _ in range(rounds):
            next_threshold = threshold**2 / 4
            assert 0 < next_threshold < threshold
            threshold = next_threshold
        assert threshold == 4 * (start / 4)**(2**rounds)
        coefficient = 2 + threshold / (2 * limit)
        exponent = 4 / coefficient
        constant = (B**4 + 1) / (exponent - 1)
        assert 2 < coefficient <= Fraction(5, 2)
        assert 1 < exponent < 2 and constant > 0
        denominator_bits = max(denominator_bits, exponent.denominator.bit_length())
    return 257, denominator_bits


def projections(rows):
    return tuple({r[i] for r in rows} for i in range(3))


def complete_pairs(rows, t):
    X, Y, Z = projections(rows)
    XZ = {(x, (1-t)*x+t*z, z) for x, z in product(X, Z)}
    XY = {(x, y, (y-(1-t)*x)/t) for x, y in product(X, Y)}
    YZ = {((y-t*z)/(1-t), y, z) for y, z in product(Y, Z)}
    C = XZ | XY | YZ
    assert all(y == (1-t)*x+t*z for x, y, z in C)
    U, V, W = projections(C)
    assert len(X)+len(Y) <= len(W)+1
    assert len(X)+len(Z) <= len(V)+1
    assert len(Y)+len(Z) <= len(U)+1
    assert len(U)+len(V)+len(W)-3 >= 2*(len(X)+len(Y)+len(Z)-3)
    return C


def check_growth():
    inputs = 0
    second_rounds = 0
    for t in (Fraction(1, 4), Fraction(1, 3), Fraction(1, 2),
              Fraction(3, 5), Fraction(4, 5)):
        ambient = [(Fraction(x), (1-t)*x+t*z, Fraction(z))
                   for x, z in product(range(-1, 2), repeat=2)]
        for count in range(1, len(ambient)+1):
            for rows in combinations(ambient, count):
                closed = complete_pairs(rows, t)
                inputs += 1
                if count <= 3:
                    complete_pairs(closed, t)
                    second_rounds += 1
    return inputs, second_rounds


def fraction_decimal(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def replay_entropy():
    rare = 0
    atoms = 0
    with localcontext() as ctx:
        ctx.prec = 80
        for n in range(1, 135):
            marginal = Fraction(n, 134)
            for i in range(25):
                cell = marginal * Fraction(i, 96)
                y = fraction_decimal(marginal)
                x = fraction_decimal(cell)
                score = x*(y.ln()-x.ln()) if x else Decimal(0)
                assert y-x-score >= y/4
                rare += 1
        for M in range(2, 100):
            for u in (Fraction(1, 2), Fraction(1, 100), Fraction(1, (3*M)**5)):
                tail = fraction_decimal(u)
                head = 1-tail
                term = tail/(M-1)
                entropy = -head*head.ln() - (M-1)*term*term.ln()
                assert entropy <= tail * (-tail.ln()+1+Decimal(M).ln())
                atoms += 1
    return rare, atoms


if __name__ == "__main__":
    tested, bits = explicit_constants()
    inputs, seconds = check_growth()
    rare, atoms = replay_entropy()
    print(json.dumps({
        "alphabet_sizes": tested,
        "largest_exponent_denominator_bits": bits,
        "one_round_supports": inputs,
        "second_round_supports": seconds,
        "rare_entropy_cells": rare,
        "near_atom_laws": atoms,
    }, indent=2))
