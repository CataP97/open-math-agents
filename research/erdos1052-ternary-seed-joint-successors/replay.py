"""Check the ternary seed arithmetic using independent integer operations."""
from math import gcd
import json


def replay():
    seed = 3**764 + 1
    cofactor, remainder = divmod(seed, 82)
    assert remainder == 0 and cofactor % 2 == 1 and cofactor % 41 != 0
    assert gcd(cofactor, 82) == 1
    assert seed % 41**2 == 533
    witness = pow(2, cofactor-1, cofactor)
    assert witness != 1

    periods = [d for d in range(1, 1529) if 1528 % d == 0 and 764 % d != 0]
    assert periods == [8, 1528]
    period_764 = min(e for e in range(1, 765) if pow(3, e, 764) == 1)
    assert period_764 == 190
    candidates = [e for e in range(1, 765) if pow(3, e, 764) == 1]
    assert candidates == [190, 380, 570, 760]
    assert all(seed % (2*3**e-1) != 0 for e in range(1, 765))

    checks = 1_000_000
    for k in range(1, checks+1):
        q = 1 + 1528*k
        assert pow(3, 764, q) != q-1
    assert (41+1) % 7 == 0 and (7+1) % 8 == 0
    return {"cofactor_digits": len(str(cofactor)), "cofactor_bits": cofactor.bit_length(),
            "cofactor": str(cofactor), "base_two_fermat_residue": str(witness),
            "order_options": periods, "order_modulo_764": period_764,
            "candidate_exponents": candidates, "pure_exponents_checked": 764,
            "primitive_candidates_checked": checks,
            "primitive_candidates_through": 1528*checks+1}


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True, indent=2))
