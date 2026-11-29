import PrimitiveBlock

/-! The ternary cost and centered divisors of the primitive binary block. -/

namespace Erdos1052EightPrime

open Finset

private theorem two_factorization_zero_of_odd {m : ℕ} (hm : Odd m) :
    m.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun h =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h))

/-- The two centered divisors at exponent eight times an odd prime. -/
theorem centered_divisor {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 0 < d)
    (h : 8 * p % (2 * d) = d) : d = 8 ∨ d = 8 * p := by
  let u := (8 * p) / (2 * d)
  have hprod : 8 * p = d * (2 * u + 1) := by
    have he := Nat.mod_add_div (8 * p) (2 * d)
    rw [h] at he
    calc
      8 * p = d + 2 * d * u := he.symm
      _ = d * (2 * u + 1) := by ring
  have h3 : (8 * p).factorization 2 = 3 := by
    rw [Nat.factorization_mul (by decide) hp.ne_zero, Finsupp.add_apply,
      two_factorization_zero_of_odd (hp.odd_of_ne_two hp2)]
    decide +kernel
  rw [hprod, Nat.factorization_mul hd.ne' (by omega), Finsupp.add_apply,
    two_factorization_zero_of_odd (show Odd (2 * u + 1) from ⟨u, rfl⟩), add_zero] at h3
  have h8 : 8 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mpr h3.ge
  obtain ⟨v, hv⟩ := h8
  have hvp : v ∣ p := by
    refine ⟨2 * u + 1, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
    rw [hprod, hv, Nat.mul_assoc]
  rcases (Nat.dvd_prime hp).mp hvp with h | h
  · left
    simpa [h] using hv
  · right
    simpa [h] using hv

theorem binary_block_one_mod_three {p C : ℕ} (hC : C * 257 = 2 ^ (8 * p) + 1) :
    (C : ZMod 3) = 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod 3)) hC
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  have hconst : (257 : ZMod 3) = 2 := by decide +kernel
  have hpow : (2 : ZMod 3) ^ 8 = 1 := by decide +kernel
  rw [hconst, pow_mul, hpow, one_pow, one_add_one_eq_two] at h
  exact mul_right_cancel₀ (by decide : (2 : ZMod 3) ≠ 0) (h.trans (one_mul _).symm)

/-- The number of primitive-source primes that charge three is even. -/
theorem source_parity {p C : ℕ} (hC : C * 257 = 2 ^ (8 * p) + 1) (hsq : Squarefree C) :
    Even (C.primeFactors.filter (fun q => q % 3 = 2)).card := by
  have hmod := binary_block_one_mod_three hC
  have hn3 : ¬ 3 ∣ C := by
    intro h
    exact one_ne_zero (hmod.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have qmod (q : ℕ) (hq : q ∈ C.primeFactors) :
      (q : ZMod 3) = if q % 3 = 2 then -1 else 1 := by
    have hq0 : q % 3 ≠ 0 := fun h =>
      hn3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hq))
    have hq3 := Nat.mod_lt q (by decide : 0 < 3)
    rw [← ZMod.natCast_mod q 3]
    by_cases ht : q % 3 = 2
    · rw [if_pos ht, ht]
      decide +kernel
    · have h1 : q % 3 = 1 := by omega
      rw [if_neg ht, h1, Nat.cast_one]
  have hprod : (∏ q ∈ C.primeFactors, if q % 3 = 2 then (-1 : ZMod 3) else 1) = 1 := by
    calc
      _ = ∏ q ∈ C.primeFactors, (q : ZMod 3) := prod_congr rfl (fun q hq => (qmod q hq).symm)
      _ = (C : ZMod 3) := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      _ = 1 := hmod
  have hsign : (-1 : ZMod 3) ^ (C.primeFactors.filter (fun q => q % 3 = 2)).card = 1 := by
    simpa [Finset.prod_ite] using hprod
  by_contra hn
  rw [(Nat.not_even_iff_odd.mp hn).neg_one_pow] at hsign
  exact (by decide : (-1 : ZMod 3) ≠ 1) hsign

/-- After charging the forced non-root five, at most four roots can be two modulo three. -/
theorem source_count_at_most_four {p C : ℕ} {R : Finset ℕ}
    (hC : C * 257 = 2 ^ (8 * p) + 1) (hsq : Squarefree C)
    (hsub : C.primeFactors ⊆ R) (h5 : 5 ∈ R) (h5out : 5 ∉ C.primeFactors)
    (hbudget : (∑ q ∈ R, (q + 1).factorization 3) ≤ 6) :
    (C.primeFactors.filter (fun q => q % 3 = 2)).card ≤ 4 := by
  have hi : insert 5 C.primeFactors ⊆ R := insert_subset h5 hsub
  have hcost := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q + 1).factorization 3)
    hi (fun _ _ _ => Nat.zero_le _)).trans hbudget
  rw [sum_insert h5out, show (5 + 1 : ℕ).factorization 3 = 1 by decide +kernel] at hcost
  let Q := C.primeFactors.filter (fun q => q % 3 = 2)
  have bound : Q.card ≤ ∑ q ∈ C.primeFactors, (q + 1).factorization 3 := by
    calc
      Q.card = ∑ _q ∈ Q, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ Q, (q + 1).factorization 3 := by
        apply sum_le_sum
        intro q hq
        have hq3 := (mem_filter.mp hq).2
        have hd : 3 ∣ q + 1 := by omega
        exact Nat.succ_le_of_lt (Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have ⟨j, hj⟩ := source_parity hC hsq
  change Q.card = j + j at hj
  change Q.card ≤ 4
  omega

#print axioms centered_divisor
#print axioms binary_block_one_mod_three
#print axioms source_parity
#print axioms source_count_at_most_four

end Erdos1052EightPrime
