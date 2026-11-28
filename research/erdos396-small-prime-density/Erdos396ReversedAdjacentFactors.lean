import Erdos396PrimePowerBlocks

/-! Exact carry recurrences for the orientation where the odd factor is larger. -/

namespace Erdos396ReversedAdjacentFactors

open Erdos396PrimePowerBlocks (central_binomial_small_offset)

private theorem one_digit {p m i : ℕ} (hp : p.Prime) (hi : 2 * i < p) :
    (p * m + i).centralBinom.factorization p = m.centralBinom.factorization p := by
  simpa only [pow_one] using
    central_binomial_small_offset (e := 1) (m := m) hp (by decide) hi

/-- When the prime divides the smaller factor, the next digit is `d * k`
and the remaining high block is `2 * k^2`. -/
theorem valuation_from_smaller_factor {p a b d i k : ℕ} (hp : p.Prime)
    (hBalance : b = 2 * a + d) (hSquare : d * b < p^2) (hi : 2 * i < p)
    (hA : a = p * k) :
    (a * b + i).centralBinom.factorization p = (2 * k^2).centralBinom.factorization p := by
  have hLow : 2 * (d * k) < p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    calc
      p * (2 * (d * k)) = d * (2 * a) := by rw [hA]; ring
      _ ≤ d * b := Nat.mul_le_mul_left d (by omega)
      _ < p^2 := hSquare
      _ = p * p := pow_two p
  have hEntry : a * b + i = p * (k * b) + i := by rw [hA]; ring
  have hCofactor : k * b = p * (2 * k^2) + d * k := by rw [hBalance, hA]; ring
  rw [hEntry, one_digit hp hi, hCofactor, one_digit hp hLow]

/-- When the prime divides the larger odd factor, the next digit is
`(p - d * k) / 2` and the remaining high block is `(k^2 - 1) / 2`. -/
theorem valuation_from_larger_factor {p a b d i k : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hBalance : b = 2 * a + d) (hOdd : Odd b)
    (hSquare : d * b < p^2) (hi : 2 * i < p) (hB : b = p * k) :
    (a * b + i).centralBinom.factorization p =
      ((k^2 - 1) / 2).centralBinom.factorization p := by
  have hLowBound : d * k < p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    calc
      p * (d * k) = d * b := by rw [hB]; ring
      _ < p^2 := hSquare
      _ = p * p := pow_two p
  have hkOdd := (Nat.odd_mul.mp (hB ▸ hOdd)).2
  have hdPos := Nat.mul_pos hd hkOdd.pos
  let j := (k^2 - 1) / 2
  have hKSq : k^2 = 2 * j + 1 := by
    obtain ⟨r, hr⟩ : Odd (k^2) := hkOdd.pow
    dsimp [j]
    omega
  have hDouble : 2 * (a * k) + d * k = 2 * (p * j) + p := calc
    _ = (2 * a + d) * k := by ring
    _ = p * k^2 := by rw [← hBalance, hB]; ring
    _ = _ := by rw [hKSq]; ring
  have hCofactor : a * k = p * j + (p - d * k) / 2 := by omega
  have hEntry : a * b + i = p * (a * k) + i := by rw [hB]; ring
  have hLow : 2 * ((p - d * k) / 2) < p := by omega
  rw [hEntry, one_digit hp hi, hCofactor, one_digit hp hLow]

/-- If the high block is below half a digit as well, the entire
valuation at the reversed pair is zero. -/
theorem valuation_zero_of_large_prime {p a b d i : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hBalance : b = 2 * a + d) (hOdd : Odd b)
    (hSquare : d * b < p^2) (hCube : b^2 < p^3) (hi : 2 * i < p)
    (hDiv : p ∣ a * b) : (a * b + i).centralBinom.factorization p = 0 := by
  have hpSq : 0 < p^2 := pow_pos hp.pos _
  rcases hp.dvd_mul.mp hDiv with ⟨k, hA⟩ | ⟨k, hB⟩
  · rw [valuation_from_smaller_factor hp hBalance hSquare hi hA]
    apply Nat.factorization_centralBinom_eq_zero_of_two_mul_lt
    apply (Nat.mul_lt_mul_left hpSq).mp
    calc
      p^2 * (2 * (2 * k^2)) = (2 * a)^2 := by rw [hA]; ring
      _ ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
      _ < p^3 := hCube
      _ = p^2 * p := pow_succ p 2
  · rw [valuation_from_larger_factor hp hd hBalance hOdd hSquare hi hB]
    have hK : k^2 < p := by
      apply (Nat.mul_lt_mul_left hpSq).mp
      calc
        p^2 * k^2 = b^2 := by rw [hB]; ring
        _ < p^3 := hCube
        _ = p^2 * p := pow_succ p 2
    exact Nat.factorization_centralBinom_eq_zero_of_two_mul_lt (by omega)

#print axioms valuation_from_smaller_factor
#print axioms valuation_from_larger_factor
#print axioms valuation_zero_of_large_prime

end Erdos396ReversedAdjacentFactors
