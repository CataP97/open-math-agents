import LegendreObstruction

/-! Above the prime-square cutoff a row and its first residue give the obstruction. -/

namespace Erdos396FirstShell

open Finset

theorem legendre_below_prime_square {p m : ℕ} (prime : p.Prime) (bound : m < p^2) :
    legendre p m = m/p := by
  have below : Nat.log p m < 2 := by
    by_cases zero : m=0
    · simp [zero]
    · exact (Nat.log_lt_iff_lt_pow prime.one_lt zero).mpr bound
  rw [legendre_eq_factorization p m prime, Nat.factorization_factorial prime below]
  have single : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [single]
  simp

theorem doubling_quotient_without_carry {n p : ℕ} (positive : 0<p)
    (noCarry : 2*(n%p)<p) : (2*n)/p=2*(n/p) := by
  have decomposition := Nat.div_add_mod n p
  have lower : (2*(n/p))*p ≤ 2*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  have upper : 2*n < (2*(n/p)+1)*p := by
    calc
      2*n = 2*((n/p)*p)+2*(n%p) := by rw [← Nat.mul_add,Nat.mul_comm (n/p) p,decomposition]
      _ < 2*((n/p)*p)+p := Nat.add_lt_add_left noCarry _
      _ = (2*(n/p)+1)*p := by ring
  have lo := (Nat.le_div_iff_mul_le positive).mpr lower
  have up := (Nat.div_lt_iff_lt_mul positive).mpr upper
  omega

theorem large_prime_window_obstruction {p n w : ℕ}
    (prime : p.Prime) (large : 2*n < p^2) (row : n%p < w) (noCarry : 2*(n%p)<p) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro divisible
  have fit := full_divisibility_needs_width divisible
  have lower : (n-w)/p < n/p := by
    apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
    have decomposition := Nat.div_add_mod n p
    have commute := Nat.mul_comm (n/p) p
    omega
  apply legendre_failure prime fit _ divisible
  rw [legendre_below_prime_square prime large,
    legendre_below_prime_square prime (show n-w < p^2 by omega),
    legendre_below_prime_square prime (show n < p^2 by omega),
    doubling_quotient_without_carry prime.pos noCarry]
  omega

end Erdos396FirstShell

#print axioms Erdos396FirstShell.legendre_below_prime_square
#print axioms Erdos396FirstShell.doubling_quotient_without_carry
#print axioms Erdos396FirstShell.large_prime_window_obstruction
