"""Replay the small finite certificates by exact integer arithmetic."""
import argparse
import math

P = 7927
STEP = 6 * P
BASES = (15853, 27541, 27949)
CUBIC_FLOOR = 1977991
SHIFT_FLOOR = 19278463
SHIFT_CUTOFF = 2 * P * 1899 - 1


def least_factor(value):
    if value % 2 == 0:
        return 2
    return next((d for d in range(3, math.isqrt(value) + 1, 2) if value % d == 0), value)


def is_prime(value):
    return value >= 2 and least_factor(value) == value


FORBIDDEN = tuple(
    p for p in range(3, 1899, 2) if p not in (19, 1783) and is_prime(p)
)


def forbidden_factor(value, exponent):
    return next((p for p in FORBIDDEN if (pow(value, exponent, p) + 1) % p == 0), None)


def disqualifying_row(value):
    divisor = least_factor(value)
    if divisor < value:
        return (0, divisor)
    for exponent in (1, 3):
        divisor = forbidden_factor(value, exponent)
        if divisor is not None:
            return (exponent, divisor)
    raise AssertionError(f"No obstruction for {value}")


def rows():
    assert SHIFT_CUTOFF == 30106745
    assert is_prime(P) and pow(2, 1321, P) == 1 and is_prime(1321)
    assert tuple(q for q in range(P) if (pow(q, 3, P) + 1) % P == 0) == (3760, 4168, 7926)
    assert all(q % 6 == 1 for q in BASES)
    assert tuple(q % P for q in BASES) == (7926, 3760, 4168)
    simple = []
    for exponent in range(1, 12, 2):
        for cofactor in (1, 19, 1783):
            q = 2**exponent * P * cofactor - 1
            if q < SHIFT_CUTOFF and is_prime(q):
                simple.append(q)
    assert simple == [SHIFT_FLOOR]
    assert SHIFT_FLOOR + 1 == 2**7 * 19 * P
    assert is_prime(CUBIC_FLOOR)
    assert forbidden_factor(CUBIC_FLOOR, 1) is None
    assert forbidden_factor(CUBIC_FLOOR, 3) is None
    assert CUBIC_FLOOR % P == 4168 and CUBIC_FLOOR % 6 == 1
    assert CUBIC_FLOOR**3 == 7738787715412653271
    arrays = []
    for base in BASES:
        assert base + 42 * STEP >= CUBIC_FLOOR
        arrays.append(tuple(
            disqualifying_row(q) if q < CUBIC_FLOOR else (0, 0)
            for j in range(42) for q in (base + STEP * j,)
        ))
    return arrays


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean-rows", action="store_true")
    args = parser.parse_args()
    arrays = rows()
    if args.lean_rows:
        for index, array in enumerate(arrays):
            rendered = [f"({e}, {p})" for e, p in array]
            wrapped = [", ".join(rendered[i:i + 7]) for i in range(0, len(rendered), 7)]
            prefix = "#[" if index == 0 else "  #["
            print(prefix + ",\n     ".join(wrapped) + ("]]" if index == 2 else "],"))
    else:
        print("Checked seed, all cubic residues, the simple cutoff and 125 obstructed cubic candidates.")
        print(f"Simple source floor {SHIFT_FLOOR}, repeated component power floor {CUBIC_FLOOR**3}.")


if __name__ == "__main__":
    main()
