import DigitSieve

/-! Primitive recursion on a digit bound avoids repeated well-founded evaluation. -/

namespace Erdos396FirstShell

open Finset

def digitSumFuel (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => if n=0 then 0 else n%p + digitSumFuel p fuel (n/p)

theorem digit_sum_fuel_eq {p fuel n : ℕ} (hp : 2 ≤ p) (small : n < p^fuel) :
    digitSumFuel p fuel n = pWeight p n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n=0 := by simpa using small
    simp [hn, digitSumFuel, pWeight, Nat.digits_zero]
  | succ fuel ih =>
    by_cases hn : n=0
    · simp [hn, digitSumFuel, pWeight, Nat.digits_zero]
    have quotient : n/p < p^fuel := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr
      simpa only [pow_succ] using small
    rw [digitSumFuel, if_neg hn, ih quotient, pWeight, pWeight,
      Nat.digits_eq_cons_digits_div (by omega : 1<p) hn, List.sum_cons]

def fastBlocked (P : Finset ℕ) (fuel w n : ℕ) : Prop :=
  2 * digitSumFuel 2 fuel n < w + digitSumFuel 2 fuel (n-w) ∨
    ∃ p ∈ P, 3 * digitSumFuel p fuel n <
      w + digitSumFuel p fuel (2*n) + digitSumFuel p fuel (n-w)

instance (P : Finset ℕ) (fuel w n : ℕ) : Decidable (fastBlocked P fuel w n) := by
  unfold fastBlocked
  infer_instance

theorem fast_blocker_impossible {P : Finset ℕ} {fuel w n : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 2 ≤ p) (size : 2*n < 2^fuel)
    (blocked : fastBlocked P fuel w n) :
    ¬ n.descFactorial w ∣ n.centralBinom := by
  intro h
  have fit := full_divisibility_needs_width h
  have hn : n < 2^fuel := by omega
  have hnW : n-w < 2^fuel := (Nat.sub_le _ _).trans_lt hn
  rcases blocked with bad | ⟨p, hp, deficit⟩
  · rw [digit_sum_fuel_eq (by decide : 2 ≤ 2) hn, digit_sum_fuel_eq (by decide : 2 ≤ 2) hnW] at bad
    exact blocked_impossible (Or.inr (Or.inl bad)) h
  · obtain ⟨prime, floor⟩ := primes p hp
    have lim : 2^fuel ≤ p^fuel := Nat.pow_le_pow_left floor _
    rw [digit_sum_fuel_eq floor (hn.trans_le lim),
      digit_sum_fuel_eq floor (size.trans_le lim),
      digit_sum_fuel_eq floor (hnW.trans_le lim)] at deficit
    exact digit_failure prime fit deficit h

#print axioms Erdos396FirstShell.digit_sum_fuel_eq
#print axioms Erdos396FirstShell.fast_blocker_impossible

end Erdos396FirstShell
