import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-! The least endpoint for a required number of binary carries. -/

namespace Erdos396BinaryEnvelope

private def v (n : ℕ) := n.factorization 2

private theorem v_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : v (a*b)=v a+v b := by
  simp only [v,Nat.factorization_mul ha hb,Finsupp.add_apply]

private theorem v_odd (n : ℕ) : v (2*n+1)=0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

private theorem factorial_even (n : ℕ) : v ((2*n).factorial)=n+v n.factorial := by
  simpa only [v,add_comm] using (Nat.factorization_factorial_mul (n:=n) Nat.prime_two)

private theorem factorial_odd (n : ℕ) : v ((2*n+1).factorial)=n+v n.factorial := by
  rw [Nat.factorial_succ (2*n),v_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
    v_odd,zero_add,factorial_even]

private theorem central_balance (n : ℕ) : v n.centralBinom+v n.factorial=n := by
  have h : n.centralBinom*n.factorial*n.factorial=(2*n).factorial := by
    simpa only [Nat.centralBinom_eq_two_mul_choose,two_mul] using
      Nat.add_choose_mul_factorial_mul_factorial n n
  have hval := congrArg v h
  rw [v_mul (Nat.mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _),v_mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _),
    factorial_even] at hval
  omega

theorem binary_carry_recurrence (n : ℕ) :
    (2*n).centralBinom.factorization 2=n.centralBinom.factorization 2 ∧
    (2*n+1).centralBinom.factorization 2=n.centralBinom.factorization 2+1 := by
  have b := central_balance n
  have e := central_balance (2*n)
  have o := central_balance (2*n+1)
  rw [factorial_even] at e
  rw [factorial_odd] at o
  change v (2*n).centralBinom=v n.centralBinom ∧ v (2*n+1).centralBinom=v n.centralBinom+1
  omega

/-- To have m binary carries the endpoint is at least 2^m-1. -/
theorem binary_minimum_bound (n : ℕ) :
    2^n.centralBinom.factorization 2 ≤ n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp
    let j := n/2
    have smaller : j < n := Nat.div_lt_self pos (by decide)
    have lower := ih j smaller
    have split : n=2*j ∨ n=2*j+1 := by unfold j; omega
    rcases split with e | o
    · rw [e,(binary_carry_recurrence j).1]
      omega
    · rw [o,(binary_carry_recurrence j).2,pow_succ]
      have dup := Nat.mul_le_mul_right 2 lower
      omega

theorem binary_least_endpoint {n m : ℕ} (many : m ≤ n.centralBinom.factorization 2) :
    2^m-1 ≤ n := by
  have le := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) many).trans (binary_minimum_bound n)
  omega

/-- A whole paid window must satisfy the sharp binary endpoint obstruction. -/
theorem whole_window_binary_lower {n k : ℕ} (paid : n.descFactorial k ∣ n.centralBinom) :
    2^k.factorial.factorization 2-1 ≤ n := by
  have d := (Nat.factorial_dvd_descFactorial n k).trans paid
  exact binary_least_endpoint
    (Nat.factorization_le_factorization_of_dvd_right d (Nat.factorial_ne_zero _) (Nat.centralBinom_ne_zero _))

theorem binary_window_within_last_digits {k : ℕ} (wide : 4 ≤ k) :
    k < 2^k.factorial.factorization 2 := by
  let d := k/2
  have d2 : 2 ≤ d := by unfold d; omega
  have factorial : v k.factorial = d + v d.factorial := by
    have cases : k=2*d ∨ k=2*d+1 := by unfold d; omega
    rcases cases with e | o
    · conv_lhs => rw [e]
      exact factorial_even d
    · conv_lhs => rw [o]
      exact factorial_odd d
  have supply : 1 ≤ v d.factorial :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.factorial_ne_zero d)).mp
      (Nat.dvd_factorial (by decide) d2)
  have total : d+1 ≤ k.factorial.factorization 2 := by
    change d+1 ≤ v k.factorial
    omega
  have pow := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) total
  have powerLower : d < 2^d := Nat.lt_two_pow_self
  have small := Nat.succ_le_of_lt powerLower
  have double := Nat.mul_le_mul_right 2 small
  rw [pow_succ] at pow
  have near : k < (d+1)*2 := by unfold d; omega
  exact near.trans_le (double.trans pow)

end Erdos396BinaryEnvelope

#print axioms Erdos396BinaryEnvelope.binary_carry_recurrence
#print axioms Erdos396BinaryEnvelope.binary_minimum_bound
#print axioms Erdos396BinaryEnvelope.binary_least_endpoint
#print axioms Erdos396BinaryEnvelope.whole_window_binary_lower
#print axioms Erdos396BinaryEnvelope.binary_window_within_last_digits
