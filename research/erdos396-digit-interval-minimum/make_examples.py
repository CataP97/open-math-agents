#!/usr/bin/env python3
"""Generate explicit Lean transitions for the two improved interval certificates."""

CASES = (
    (3, 26, 536799359, 536800255, 19, 10, 3),
    (7, 28, 2144796559, 2144796671, 12, 7, 3),
)


def bit(state, shift):
    return (state >> shift) & 1


def step(p, q, w, lo, hi, d, state):
    a, b, c = (v//q % p for v in (w, lo, hi))
    borrow = d < a or (d == a and bit(state, 0))
    carry = 2*d + bit(state, 1) >= p
    below = d < b or (d == b and bit(state, 2))
    above = c < d or (c == d and bit(state, 3))
    index = borrow + 2*carry + 4*below + 8*above
    reward = w//(q*p) + borrow - carry
    return index, reward


def trace(p, w, lo, hi, digits):
    table = [0] * 4 + [None] * 12
    yield digits, table
    for j in reversed(range(digits)):
        next_table = []
        for state in range(16):
            values = []
            for d in range(p):
                s, reward = step(p, p**j, w, lo, hi, d, state)
                if table[s] is not None:
                    values.append(reward + table[s])
            next_table.append(min(values, default=None))
        table = next_table
        yield j, table


def endpoint_deficit(p, w, n, digits):
    return sum(3*(n//q) - (2*n)//q - (n-w)//q for q in (p**j for j in range(1, digits+1)))


def lean_values(values):
    return "#v[" + ", ".join("none" if v is None else f"some ({v})" for v in values) + "]"


def main():
    print("""import IntervalTable
import PrunedBranches

/-! Recorded suffix tables checked by Lean for two sixth-shell intervals. -/

namespace Erdos396DigitInterval

open Finset Erdos396PrefixInterval

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000""")
    audits = []
    for p, w, lo, hi, digits, bits, slack in CASES:
        assert lo == hi - (2**bits - 2**(bits-slack))
        assert 2*hi < p**digits
        for j, values in trace(p, w, lo, hi, digits):
            print(f"\nprivate theorem trace{w}_{j} :")
            print(f"    table {p} {w} {lo} {hi} {j} {digits-j} =")
            print(f"      {lean_values(values)} := by")
            if j != digits:
                print(f"  rw [table,trace{w}_{j+1}]")
            print("  decide +kernel")
        costs = [(endpoint_deficit(p, w, n, digits), n) for n in range(lo, hi+1)]
        best, witness = min(costs)
        assert best == values[0] == 1
        print(f"""
theorem width{w}_minimum :
    intervalMinimum {p} {w} {lo} {hi} {digits} = some 1 := by
  rw [intervalMinimum,trace{w}_0]
  decide +kernel

theorem width{w}_attains :
    sumDeficit {p} {w} {witness} {digits+1} = 1 := by decide +kernel

theorem width{w}_digit_prefix :
    MaskExcluded {w} {bits} {slack} {hi} := by
  intro H within count
  dsimp only
  apply digit_interval_obstruction (p:={p}) (digits:={digits}) (lo:={lo}) (hi:={hi})
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    width{w}_minimum (by decide +kernel)
  · have h := Nat.sub_le_sub_left (removal_sum_le within count) {hi}
    have left : {hi}-removalCap {bits} {slack} = {lo} := by decide +kernel
    exact left ▸ h
  · exact Nat.sub_le _ _
""")
        audits.extend((f"width{w}_minimum", f"width{w}_attains", f"width{w}_digit_prefix"))
    print("end Erdos396DigitInterval\n")
    for theorem in audits:
        print(f"#print axioms Erdos396DigitInterval.{theorem}")


if __name__ == "__main__":
    main()
