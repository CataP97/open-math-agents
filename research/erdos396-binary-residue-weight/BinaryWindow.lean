import BinaryResidueWeight
import Mathlib.Data.Nat.Choose.Factorization

/-! The exact two-adic comparison for a descending window in a fixed low block. -/

namespace Erdos396BinaryResidueWeight

private theorem factorization_shift {low high suffix : ℕ} (hPos : 0 < low)
    (hLow : low < 2 ^ suffix) :
    (low + 2 ^ suffix * high).factorization 2 = low.factorization 2 := by
  let n := low + 2 ^ suffix * high
  have hN : n ≠ 0 := by dsimp [n]; omega
  have hL : low ≠ 0 := hPos.ne'
  have hMod : n ≡ low [MOD 2 ^ suffix] := by
    have hZero : 2 ^ suffix * high ≡ 0 [MOD 2 ^ suffix] :=
      (dvd_mul_right (2 ^ suffix) high).modEq_zero_nat
    exact (Nat.ModEq.refl low).add hZero
  have hNo : ¬ 2 ^ suffix ∣ low := fun hd => (not_le_of_gt hLow) (Nat.le_of_dvd hPos hd)
  have hLessLow : low.factorization 2 < suffix := by
    exact Nat.lt_of_not_ge (fun h => hNo ((Nat.prime_two.pow_dvd_iff_le_factorization hL).2 h))
  have hLessN : n.factorization 2 < suffix := by
    exact Nat.lt_of_not_ge (fun h => hNo ((hMod.dvd_iff dvd_rfl).1
      ((Nat.prime_two.pow_dvd_iff_le_factorization hN).2 h)))
  apply le_antisymm
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization hL).1
    exact (hMod.dvd_iff (pow_dvd_pow 2 hLessN.le)).1
      ((Nat.prime_two.pow_dvd_iff_le_factorization hN).2 le_rfl)
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization hN).1
    exact (hMod.dvd_iff (pow_dvd_pow 2 hLessLow.le)).2
      ((Nat.prime_two.pow_dvd_iff_le_factorization hL).2 le_rfl)

/-- The demanded valuation is constant on each fixed low block containing
all the window terms as positive integers. -/
theorem window_demand_fixed {low high suffix width : ℕ}
    (hWidth : width ≤ low) (hLow : low < 2 ^ suffix) :
    ((low + 2 ^ suffix * high).descFactorial width).factorization 2 =
      (low.descFactorial width).factorization 2 := by
  induction width with
  | zero => simp
  | succ width ih =>
    let n := low + 2 ^ suffix * high
    have hSub : n - width = low - width + 2 ^ suffix * high := by dsimp [n]; omega
    have hLSub : 0 < low - width := by omega
    have hNSub : n - width ≠ 0 := by omega
    have hNPrev : n.descFactorial width ≠ 0 :=
      (Nat.descFactorial_pos.2 (by dsimp [n]; omega)).ne'
    have hLPrev : low.descFactorial width ≠ 0 :=
      (Nat.descFactorial_pos.2 (by omega)).ne'
    change (n.descFactorial (width + 1)).factorization 2 =
      (low.descFactorial (width + 1)).factorization 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.factorization_mul hNSub hNPrev, Nat.factorization_mul hLSub.ne' hLPrev]
    simp only [Finsupp.add_apply]
    rw [hSub, factorization_shift hLSub (by omega : low - width < 2 ^ suffix),
      ih (by omega)]

/-- Legendre's formula at two gives the binary weight of the endpoint. -/
theorem central_binomial_binary_valuation (n : ℕ) :
    n.centralBinom.factorization 2 = weight n := by
  have hProd : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rwa [show 2 * n - n = n by omega] at h
  have hVal := congrArg (fun k : ℕ => k.factorization 2) hProd
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) n.factorial_ne_zero)
    n.factorial_ne_zero, Nat.factorization_mul (Nat.centralBinom_ne_zero n)
    n.factorial_ne_zero, Finsupp.add_apply] at hVal
  have hDouble : (2 * n).factorial.factorization 2 = n.factorial.factorization 2 + n :=
    Nat.factorization_factorial_mul Nat.prime_two
  have hLegendre := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  have hLe := Nat.digit_sum_le 2 n
  simp only [Nat.reduceSub, one_mul] at hLegendre
  unfold weight
  omega

/-- At fixed low bits, the two-adic comparison depends only on the weight
of the remaining bits. The odd-prime comparisons are separate. -/
theorem window_binary_valuation {low high suffix width : ℕ}
    (hWidth : width ≤ low) (hLow : low < 2 ^ suffix) :
    ((low + 2 ^ suffix * high).descFactorial width).factorization 2 ≤
      (low + 2 ^ suffix * high).centralBinom.factorization 2 ↔
      (low.descFactorial width).factorization 2 ≤ weight low + weight high := by
  rw [window_demand_fixed hWidth hLow, central_binomial_binary_valuation,
    weight_block hLow]

/-- Lift a modular walk to an endpoint with prescribed low bits, a
controlled size, and the required two-adic supply. -/
theorem window_from_residue_walk {low suffix width modulus period residue : ℕ}
    (hWidth : width ≤ low) (hLow : low < 2 ^ suffix)
    (hPeriod : 2 ^ period ≡ 1 [MOD modulus]) (exponents : List ℕ)
    (hSmall : ∀ e ∈ exponents, e < period)
    (hResidue : powersSum exponents ≡ residue [MOD modulus])
    (hSupply : (low.descFactorial width).factorization 2 ≤ weight low + exponents.length) :
    ∃ n < 2 ^ (suffix + period * exponents.length),
      n % (2 ^ suffix) = low ∧
      n ≡ low + 2 ^ suffix * residue [MOD modulus] ∧
      (n.descFactorial width).factorization 2 ≤ n.centralBinom.factorization 2 := by
  obtain ⟨high, hHigh, hCongruence, hWeight⟩ :=
    lifts_to_binary hPeriod exponents rfl hSmall hResidue
  let n := low + 2 ^ suffix * high
  refine ⟨n, ?_, ?_, (Nat.ModEq.refl low).add (hCongruence.mul_left _), ?_⟩
  · calc
      n < 2 ^ suffix * (high + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_right hLow _
          |>.trans_eq (Nat.add_comm _ _)
      _ ≤ 2 ^ suffix * 2 ^ (period * exponents.length) := Nat.mul_le_mul_left _ hHigh
      _ = _ := (pow_add _ _ _).symm
  · have hZero : 2 ^ suffix * high ≡ 0 [MOD 2 ^ suffix] :=
      (dvd_mul_right (2 ^ suffix) high).modEq_zero_nat
    have hMod : n ≡ low [MOD 2 ^ suffix] := (Nat.ModEq.refl low).add hZero
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hLow] using hMod
  · change ((low + 2 ^ suffix * high).descFactorial width).factorization 2 ≤
      (low + 2 ^ suffix * high).centralBinom.factorization 2
    rw [window_binary_valuation hWidth hLow, hWeight]
    exact hSupply

#print axioms window_demand_fixed
#print axioms central_binomial_binary_valuation
#print axioms window_binary_valuation
#print axioms window_from_residue_walk

end Erdos396BinaryResidueWeight
