"""Check the Dickson residues and the predicted two-adic image at finite moduli."""

from collections import Counter
import json


def traces(t, count, modulus):
    left, right = 2, t % modulus
    for _ in range(count):
        yield left
        left, right = right, (t * right - left) % modulus


def main():
    for t in range(16):
        values = list(traces(t, 24, 16))
        assert values[:12] == values[12:]
        for m, value in enumerate(values):
            assert (value == 12) == (t == 12 and m % 2 == 1)
            if t == 3:
                assert value not in (12, 13)
    depth, parameters, checked = 0, 0, 0
    for t in range(-116, 141, 16):
        assert t % 16 == 12
        parameters += 1
        for s in range(4, 16):
            modulus = 2**s
            values = list(traces(t, modulus // 4, modulus))
            for offset in (1, 3):
                residues = values[offset::4]
                assert Counter(residues) == Counter(range(t % 16, modulus, 16))
                assert residues.count(modulus - 4) == 1
                checked += len(residues)
            depth = s
    print(json.dumps({
        "modulo_sixteen_trace_checks": 16 * 24,
        "lifting_parameter_samples": parameters,
        "lifting_residues_checked": checked,
        "largest_lifting_modulus": 2**depth,
    }))


if __name__ == "__main__":
    main()
