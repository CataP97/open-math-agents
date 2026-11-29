"""Replay the finite congruences and forced component factorizations."""
from math import isqrt


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def check_seven():
    accepted = 0
    for q in range(49):
        if q % 7:
            assert pow(q, 42, 49) == 1
        for exponent in range(42):
            exact = (pow(q, exponent, 7) + 1) % 7 == 0
            exact = exact and (pow(q, exponent, 49) + 1) % 49 != 0
            if exponent % 3 == 0:
                residue_condition = q % 7 in (3, 5, 6) and q not in (19, 31, 48)
            else:
                residue_condition = q % 7 == 6 and q != 48
            predicted = exponent % 2 == 1 and exponent % 7 != 0 and residue_condition
            assert exact == predicted, (q, exponent)
            accepted += exact
    assert all((1 + pow(2, e, 7)) % 7 for e in range(3))
    return accepted


def check_shared_suppliers():
    for demand, modulus, residue in ((7, 42, 13), (35, 210, 139), (175, 1050, 349)):
        actual = [q for q in range(modulus) if q % 6 == 1 and (1 + q) % demand == 0]
        assert actual == [residue]
        assert is_prime(residue)
    assert 13 + 1 == 2 * 7
    assert 139 + 1 == 2**2 * 5 * 7
    assert 349 + 1 == 2 * 5**2 * 7


def check_five_chain():
    for p in (5, 13, 17, 79, 157, 313, 11489):
        assert is_prime(p)
    assert 5**2 + 1 == 2 * 13
    assert 5**4 + 1 == 2 * 313
    assert 5**8 + 1 == 2 * 17 * 11489
    assert 313 + 1 == 2 * 157 and 157 + 1 == 2 * 79 and 79 + 1 == 2**4 * 5
    assert all(p % 3 == 1 for p in (13, 313, 157, 79))
    assert all(p % 3 == 2 for p in (17, 11489))
    for e in range(2, 130, 2):
        if e % 4 == 2:
            assert (pow(5, e, 13) + 1) % 13 == 0
        if e % 8 == 4:
            assert (pow(5, e, 313) + 1) % 313 == 0
        if e % 16 == 8:
            assert (pow(5, e, 17 * 11489) + 1) % (17 * 11489) == 0


if __name__ == "__main__":
    accepted = check_seven()
    check_shared_suppliers()
    check_five_chain()
    print(f"Checked 2058 modulo-49/exponent rows, including {accepted} exact-one cases.")
    print("Checked the three joint simple minima and the five-component chains through exponent 128.")
