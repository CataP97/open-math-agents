import SmallBinaryCertificate

/-! The first three binary exponents in the branch congruent to two modulo four. -/

namespace Erdos1052SmallBinary

open Finset

private theorem exact_valuation {n p k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hDvd : p ^ k ∣ n) (hNot : ¬ p ^ (k + 1) ∣ n) :
    n.factorization p = k := by
  have hL := (hp.pow_dvd_iff_le_factorization hn).mp hDvd
  exact le_antisymm
    (Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => hNot ((hp.pow_dvd_iff_le_factorization hn).mpr h))))
    hL

private theorem binary_4 : (4 : ℕ).factorization 2 = 2 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_6 : (6 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_8 : (8 : ℕ).factorization 2 = 3 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_12 : (12 : ℕ).factorization 2 = 2 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_14 : (14 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_18 : (18 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_20 : (20 : ℕ).factorization 2 = 2 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_24 : (24 : ℕ).factorization 2 = 3 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_30 : (30 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_32 : (32 : ℕ).factorization 2 = 5 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_38 : (38 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_42 : (42 : ℕ).factorization 2 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_44 : (44 : ℕ).factorization 2 = 2 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem binary_48 : (48 : ℕ).factorization 2 = 4 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_5_3 : (5 : ℕ).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_5 : (5 : ℕ).factorization 5 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_5_7 : (5 : ℕ).factorization 7 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_11 : (5 : ℕ).factorization 11 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_13 : (5 : ℕ).factorization 13 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_17 : (5 : ℕ).factorization 17 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_19 : (5 : ℕ).factorization 19 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_23 : (5 : ℕ).factorization 23 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_29 : (5 : ℕ).factorization 29 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_31 : (5 : ℕ).factorization 31 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_37 : (5 : ℕ).factorization 37 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_41 : (5 : ℕ).factorization 41 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_43 : (5 : ℕ).factorization 43 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_5_47 : (5 : ℕ).factorization 47 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_3 : (65 : ℕ).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_5 : (65 : ℕ).factorization 5 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_65_7 : (65 : ℕ).factorization 7 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_11 : (65 : ℕ).factorization 11 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_13 : (65 : ℕ).factorization 13 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_65_17 : (65 : ℕ).factorization 17 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_19 : (65 : ℕ).factorization 19 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_23 : (65 : ℕ).factorization 23 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_29 : (65 : ℕ).factorization 29 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_31 : (65 : ℕ).factorization 31 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_37 : (65 : ℕ).factorization 37 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_41 : (65 : ℕ).factorization 41 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_43 : (65 : ℕ).factorization 43 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_65_47 : (65 : ℕ).factorization 47 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_3 : (1025 : ℕ).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_5 : (1025 : ℕ).factorization 5 = 2 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_1025_7 : (1025 : ℕ).factorization 7 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_11 : (1025 : ℕ).factorization 11 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_13 : (1025 : ℕ).factorization 13 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_17 : (1025 : ℕ).factorization 17 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_19 : (1025 : ℕ).factorization 19 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_23 : (1025 : ℕ).factorization 23 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_29 : (1025 : ℕ).factorization 29 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_31 : (1025 : ℕ).factorization 31 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_37 : (1025 : ℕ).factorization 37 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_41 : (1025 : ℕ).factorization 41 = 1 :=
  exact_valuation (by decide) (by decide) (by decide) (by decide)

private theorem seed_1025_43 : (1025 : ℕ).factorization 43 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

private theorem seed_1025_47 : (1025 : ℕ).factorization 47 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide)

set_option maxHeartbeats 2000000 in
theorem certificate_two :
    (9/8 : ℚ)^3 * (9/10 : ℚ)^2 *
      (∏ p ∈ smallPrimes, reserve 2 p (9/8) (9/10)) = 200/147 := by
  norm_num [smallPrimes, Finset.prod_insert, reserve, localCap, simpleCap, repeatCap, max_def,
    binary_4, binary_6, binary_8, binary_12, binary_14,
    binary_18, binary_20, binary_24, binary_30, binary_32,
    binary_38, binary_42, binary_44, binary_48, seed_5_3,
    seed_5_5, seed_5_7, seed_5_11, seed_5_13, seed_5_17,
    seed_5_19, seed_5_23, seed_5_29, seed_5_31, seed_5_37,
    seed_5_41, seed_5_43, seed_5_47]

set_option maxHeartbeats 2000000 in
theorem certificate_six :
    (19/18 : ℚ)^7 * (19/20 : ℚ)^2 *
      (∏ p ∈ smallPrimes, reserve 6 p (19/18) (19/20)) = 351360/187187 := by
  norm_num [smallPrimes, Finset.prod_insert, reserve, localCap, simpleCap, repeatCap, max_def,
    binary_4, binary_6, binary_8, binary_12, binary_14,
    binary_18, binary_20, binary_24, binary_30, binary_32,
    binary_38, binary_42, binary_44, binary_48, seed_65_3,
    seed_65_5, seed_65_7, seed_65_11, seed_65_13, seed_65_17,
    seed_65_19, seed_65_23, seed_65_29, seed_65_31, seed_65_37,
    seed_65_41, seed_65_43, seed_65_47]

set_option maxHeartbeats 2000000 in
theorem certificate_ten :
    (29/28 : ℚ)^11 * (31/32 : ℚ)^2 *
      (∏ p ∈ smallPrimes, reserve 10 p (29/28) (31/32)) = 15501312/7858675 := by
  norm_num [smallPrimes, Finset.prod_insert, reserve, localCap, simpleCap, repeatCap, max_def,
    binary_4, binary_6, binary_8, binary_12, binary_14,
    binary_18, binary_20, binary_24, binary_30, binary_32,
    binary_38, binary_42, binary_44, binary_48, seed_1025_3,
    seed_1025_5, seed_1025_7, seed_1025_11, seed_1025_13, seed_1025_17,
    seed_1025_19, seed_1025_23, seed_1025_29, seed_1025_31, seed_1025_37,
    seed_1025_41, seed_1025_43, seed_1025_47]

/-- The binary ledger and two repeated odd primes rule out the first
three values of the binary valuation congruent to two modulo four. -/
theorem small_exponents_excluded {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hRepeated : 2 ≤ S.card)
    (hMod : padicValNat 2 n % 4 = 2)
    (hLedger : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p).factorization 2) :
    14 ≤ padicValNat 2 n := by
  by_contra! hSmall
  have hValues : padicValNat 2 n = 2 ∨ padicValNat 2 n = 6 ∨ padicValNat 2 n = 10 := by
    omega
  have hFact := Nat.factorization_def n Nat.prime_two
  rcases hValues with h | h | h
  · have hLe := price_certificate (R := 9/8) (Q := 9/10) hn (hFact.trans h)
      (by decide) hS hRepeated (by simpa only [h] using hLedger)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [certificate_two] at hLe
    exact (by norm_num : ¬ (2^(2+1) / (1 + (2 : ℚ)^2) ≤ 200/147)) hLe
  · have hLe := price_certificate (R := 19/18) (Q := 19/20) hn (hFact.trans h)
      (by decide) hS hRepeated (by simpa only [h] using hLedger)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [certificate_six] at hLe
    exact (by norm_num : ¬ (2^(6+1) / (1 + (2 : ℚ)^6) ≤ 351360/187187)) hLe
  · have hLe := price_certificate (R := 29/28) (Q := 31/32) hn (hFact.trans h)
      (by decide) hS hRepeated (by simpa only [h] using hLedger)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [certificate_ten] at hLe
    exact (by norm_num : ¬ (2^(10+1) / (1 + (2 : ℚ)^10) ≤ 15501312/7858675)) hLe

#print axioms certificate_two
#print axioms certificate_six
#print axioms certificate_ten
#print axioms small_exponents_excluded

end Erdos1052SmallBinary
