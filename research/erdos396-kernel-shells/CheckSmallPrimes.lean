import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Primality up to 4093 from small primes and a single coprimality test. -/
namespace Erdos396KernelShell

private def smallTable : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

private theorem small_table_prime : ∀ p∈smallTable, p.Prime := by
  intro p member
  simp only [smallTable,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def trialProduct : ℕ :=
  1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000

private theorem trial_product_eq : trialProduct=Nat.factorial 63 := by decide +kernel

def smallPrimeTest (p : ℕ) : Bool :=
  (decide (2≤p) && decide (p≤4093)) &&
    (decide (p∈smallTable) || decide (Nat.gcd p trialProduct=1))

private theorem small_prime_test_sound {p : ℕ} (test : smallPrimeTest p=true) :
    p.Prime ∧ 2≤p := by
  simp only [smallPrimeTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨lower,upper⟩,table | coprime⟩ := test
  · exact ⟨small_table_prime p table,lower⟩
  refine ⟨?_,lower⟩
  by_contra composite
  have sq := Nat.minFac_sq_le_self (by omega : 0<p) composite
  have mf := Nat.minFac_prime (by omega : p≠1)
  have bound : p.minFac≤63 := by
    by_contra! larger
    have cmp := Nat.pow_le_pow_left (by omega : 64≤p.minFac) 2
    omega
  have divisor := Nat.dvd_factorial mf.pos bound
  rw [←trial_product_eq] at divisor
  have both := Nat.dvd_gcd (Nat.minFac_dvd p) divisor
  rw [coprime] at both
  exact mf.not_dvd_one both

theorem small_primes_certified {P : List ℕ} (checked : P.all smallPrimeTest=true) :
    ∀ p∈P, p.Prime ∧ 2≤p := by
  intro p member
  exact small_prime_test_sound (List.all_eq_true.mp checked p member)

end Erdos396KernelShell

#print axioms Erdos396KernelShell.small_primes_certified
