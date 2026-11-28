import BinaryWindow

/-! The two-adic demand when a descending window crosses a binary block boundary. -/

namespace Erdos396BinaryResidueWeight

/-- At most one term crosses through a zero low block. Its valuation carries
the additional contribution from the high part. -/
theorem window_demand_crosses_boundary {low high suffix width : ℕ}
    (hCrosses : low < width) (hWidth : width ≤ 2 ^ suffix) (hHigh : 0 < high) :
    ((low + 2 ^ suffix * high).descFactorial width).factorization 2 =
      (low.descFactorial low).factorization 2 + suffix + high.factorization 2 +
        ((2 ^ suffix - 1).descFactorial (width - (low + 1))).factorization 2 := by
  let n := low + 2 ^ suffix * high
  have hPower : 0 < (2 : ℕ) ^ suffix := by positivity
  have hEnd : n - (low + 1) = 2 ^ suffix - 1 + 2 ^ suffix * (high - 1) := by
    calc
      _ = 2 ^ suffix * high - 1 := by dsimp [n]; omega
      _ = _ := by
        conv_lhs => rw [show high = (high - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
  have hMiddle : n - low = 2 ^ suffix * high := by dsimp [n]; omega
  have hPre : n.descFactorial low ≠ 0 :=
    (Nat.descFactorial_pos.2 (by dsimp [n]; omega)).ne'
  have hPost : (n - (low + 1)).descFactorial (width - (low + 1)) ≠ 0 :=
    (Nat.descFactorial_pos.2 (by rw [hEnd]; omega)).ne'
  have hMiddleNZ : (2 ^ suffix * high : ℕ) ≠ 0 := mul_ne_zero hPower.ne' hHigh.ne'
  have hMul := Nat.descFactorial_mul_descFactorial (n := n) (k := low + 1) (m := width)
    (by omega)
  have hPreVal : (n.descFactorial low).factorization 2 = (low.descFactorial low).factorization 2 :=
    window_demand_fixed le_rfl (by omega)
  have hPostVal :
      ((n - (low + 1)).descFactorial (width - (low + 1))).factorization 2 =
        ((2 ^ suffix - 1).descFactorial (width - (low + 1))).factorization 2 := by
    rw [hEnd]
    exact window_demand_fixed (by omega) (by omega)
  change (n.descFactorial width).factorization 2 = _
  rw [← hMul, Nat.descFactorial_succ, hMiddle,
    Nat.factorization_mul hPost (mul_ne_zero hMiddleNZ hPre),
    Nat.factorization_mul hMiddleNZ hPre, Nat.factorization_mul hPower.ne' hHigh.ne']
  simp only [Finsupp.add_apply, hPreVal, hPostVal, Nat.factorization_pow_self Nat.prime_two]
  ac_rfl

/-- The exact comparison across a block boundary, including the valuation
of the unique term with all zero low bits. -/
theorem window_binary_valuation_crosses_boundary {low high suffix width : ℕ}
    (hCrosses : low < width) (hWidth : width ≤ 2 ^ suffix) (hHigh : 0 < high) :
    ((low + 2 ^ suffix * high).descFactorial width).factorization 2 ≤
      (low + 2 ^ suffix * high).centralBinom.factorization 2 ↔
      (low.descFactorial low).factorization 2 + suffix + high.factorization 2 +
        ((2 ^ suffix - 1).descFactorial (width - (low + 1))).factorization 2 ≤
      weight low + weight high := by
  rw [window_demand_crosses_boundary hCrosses hWidth hHigh,
    central_binomial_binary_valuation, weight_block (hCrosses.trans_le hWidth)]

#print axioms window_demand_crosses_boundary
#print axioms window_binary_valuation_crosses_boundary

end Erdos396BinaryResidueWeight
