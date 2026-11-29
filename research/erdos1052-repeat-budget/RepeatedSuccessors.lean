import RepeatedBudget
import LaterDepthExclusions

/-! A second copy of 3 forces a successor in the class 2 modulo 3 to be repeated. -/
namespace Erdos1052RepeatedBudget

open Erdos1052LaterDepth Erdos1052WindowSupport
open private duplicated_successor simple_outside odd_component_divides low_simple from LaterDepthExclusions

theorem prime_two_mod_three_repeats {n q : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (floor : ∀ p∈S, 25000≤p)
    (five : 5∣n) (prime : q.Prime) (odd : q≠2) (distinct : q≠5) (present : q∣n)
    (residue : q%3=2) : q∈S := by
  by_contra outside
  have n0 := perfect.2.ne'
  have oneQ := simple_outside n0 repeated prime odd present outside
  have oneFive := simple_outside n0 repeated (by norm_num : Nat.Prime 5) (by decide) five
    (fun h => (by decide : ¬25000≤5) (floor 5 h))
  have supply : 3∣q+1 := by omega
  have square := duplicated_successor perfect prime (by norm_num : Nat.Prime 5) present five
    distinct oneQ oneFive supply (by decide : 3∣5+1) (by decide : Odd (3:ℕ))
  have three := (repeated 3).mpr ⟨Nat.prime_three,by decide,square⟩
  exact (by decide : ¬25000≤3) (floor 3 three)

theorem low_prime_successor_floor {n k p q : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (floor : ∀ r∈S, 25000≤r)
    (seed : 65537∈S) (mass : ∏ r∈S, factor r≤5001/5000)
    (depth : padicValNat 2 (n.factorization 65537)=k)
    (high : ∀ r∈S, r∣65537^(2^k)+1 → 2^(k+16)∣r-1)
    (root : LowPrime k p) (five : 5∣n)
    (prime : q.Prime) (odd : q≠2) (distinct : q≠5) (residue : q%3=2) (divides : q∣p+1) :
    40422≤q := by
  by_cases key : q=65537
  · subst q
    decide
  obtain ⟨pn,one⟩ := low_simple perfect repeated seed depth high root
  have mp := Nat.mem_primeFactors.mpr ⟨root.1,pn,perfect.2.ne'⟩
  have supply : q∣component n p := by simpa [component,one,add_comm] using divides
  have qn := odd_component_divides perfect mp (prime.odd_of_ne_two odd) supply
  have qr := prime_two_mod_three_repeats perfect repeated floor five prime odd distinct qn residue
  exact repeated_floor_with_seed seed qr key prime.pos mass

end Erdos1052RepeatedBudget

#print axioms Erdos1052RepeatedBudget.prime_two_mod_three_repeats
#print axioms Erdos1052RepeatedBudget.low_prime_successor_floor
