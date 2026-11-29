import PrimitiveBlock

/-! Arithmetic certificate for the first remaining prime above five. -/

namespace Erdos1052EightPrime

open Finset

def threshold : ℚ := 187353 / 131072 - 1 / 10^20

def factorBound (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem factor_bound_antitone {q r : ℕ} (hq : 1 < q) (hqr : q ≤ r) :
    factorBound r ≤ factorBound q := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hqr' : (q : ℚ) ≤ r := by exact_mod_cast hqr
  unfold factorBound
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hqr']

private theorem attached_small_table :
    ∀ q : Fin 59, q.val.Prime → 32 ≤ q.val → ¬ 5 ∣ q.val + 1 := by decide +kernel

/-- A terminal attached to five has ratio at most `30 / 29` past 31. -/
theorem attached_to_five {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q) (h5 : 5 ∣ q + 1) :
    factorBound q ≤ 30 / 29 := by
  have h59 : 59 ≤ q := by
    by_contra! h
    exact attached_small_table ⟨q, h⟩ hq h32 h5
  exact (factor_bound_antitone (q := 59) (by decide) h59).trans (by norm_num [factorBound])

private theorem pure_small_table :
    ∀ q : Fin 141, q.val.Prime → 32 ≤ q.val → q.val ≠ 47 → 3 ∣ q.val + 1 →
      (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
      q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by decide +kernel

/-- Positive-cost pure terminals other than 47 pay at most `(71 / 70)^v`. -/
theorem pure_terminal_price {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q)
    (h47 : q ≠ 47) (h3 : 3 ∣ q + 1)
    (hs : ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    factorBound q ≤ (71 / 70 : ℚ) ^ (q + 1).factorization 3 := by
  by_cases h141 : 141 ≤ q
  · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) h3
    calc
      _ ≤ factorBound 141 := factor_bound_antitone (by decide) h141
      _ = (71 / 70 : ℚ) ^ 1 := by norm_num [factorBound]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have ht : q = 53 ∨ q = 71 ∨ q = 107 :=
      pure_small_table ⟨q, by omega⟩ hq h32 h47 h3 hs
    rcases ht with rfl | rfl | rfl <;> decide +kernel

theorem all_terminals_above_31_too_small :
    (6 / 5 : ℚ) * (128 / 125) * (30 / 29) * (24 / 23) * (71 / 70)^4 < threshold := by
  norm_num [threshold]

def secondPrimeChoices : Finset ℕ := {19, 23, 29, 31}

private theorem second_prime_table :
    ∀ q : Fin 32, q.val.Prime → 5 < q.val → q.val ∉ fixedPrimes →
      (∀ r : Fin 33, r.val.Prime → 3 < r.val → r.val ∣ q.val + 1 → r.val = 5) →
      ¬ 25 ∣ q.val + 1 → q.val ∈ secondPrimeChoices := by decide +kernel

theorem second_prime_choices {q : ℕ} (hq : q.Prime) (h5 : 5 < q) (h31 : q ≤ 31)
    (hfixed : q ∉ fixedPrimes)
    (hchild : ∀ r : ℕ, r.Prime → 3 < r → r ∣ q + 1 → r = 5) (hsq : ¬ 25 ∣ q + 1) :
    q ∈ secondPrimeChoices :=
  second_prime_table ⟨q, by omega⟩ hq h5 hfixed (fun r => hchild r.val) hsq

#print axioms attached_to_five
#print axioms pure_terminal_price
#print axioms all_terminals_above_31_too_small
#print axioms second_prime_table
#print axioms second_prime_choices

end Erdos1052EightPrime
