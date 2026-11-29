import FastDigitSieve

/-! Traverse the bit masks directly, without constructing or deduplicating endpoints. -/

namespace Erdos396FirstShell

open Finset

def checkMasks (test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, endpoint => test endpoint
  | _+1, 0, endpoint => test endpoint
  | bits+1, slack+1, endpoint =>
    checkMasks test bits (slack+1) endpoint &&
      checkMasks test bits slack (endpoint - 2^bits)

theorem check_masks_sound {test : ℕ → Bool} {bits slack endpoint : ℕ}
    (checked : checkMasks test bits slack endpoint = true)
    {H : Finset ℕ} (sub : H ⊆ range bits) (card : H.card ≤ slack) :
    test (endpoint - ∑ j ∈ H, (2:ℕ)^j) = true := by
  induction bits generalizing slack endpoint H with
  | zero =>
    have empty : H=∅ := subset_empty.mp (by simpa using sub)
    simpa only [checkMasks, empty, sum_empty, Nat.sub_zero] using checked
  | succ bits ih =>
    cases slack with
    | zero =>
      have empty : H=∅ := card_eq_zero.mp (by omega)
      simpa only [checkMasks, empty, sum_empty, Nat.sub_zero] using checked
    | succ slack =>
      simp only [checkMasks, Bool.and_eq_true] at checked
      by_cases last : bits ∈ H
      · have low : H.erase bits ⊆ range bits := by
          intro j hj
          obtain ⟨neq, inside⟩ := mem_erase.mp hj
          have hi := mem_range.mp (sub inside)
          exact mem_range.mpr (by omega)
        have size : (H.erase bits).card ≤ slack := by
          rw [card_erase_of_mem last]
          omega
        have ok := ih checked.2 low size
        have equal : (∑ j ∈ H.erase bits, (2:ℕ)^j) + 2^bits = ∑ j ∈ H, (2:ℕ)^j :=
          sum_erase_add H (fun j => (2:ℕ)^j) last
        rw [Nat.sub_sub, Nat.add_comm (2^bits), equal] at ok
        exact ok
      · have low : H ⊆ range bits := by
          intro j hj
          have hi := mem_range.mp (sub hj)
          have neq : j ≠ bits := fun h => last (h ▸ hj)
          exact mem_range.mpr (by omega)
        exact ih checked.1 low card

theorem bound_from_checked_masks {P : Finset ℕ} {w n : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 2 ≤ p)
    (checked : checkMasks (fun x => decide (fastBlocked P (demand w+4) w x))
      (demand w+3) 3 (2^(demand w+3)-1) = true)
    (h : n.descFactorial w ∣ n.centralBinom) :
    2^(demand w+3) ≤ n := by
  by_contra! low
  obtain ⟨H, sub, card, val⟩ := missing_bits (binary_demand_le h) low
  have obstruction := check_masks_sound checked sub card
  rw [← val] at obstruction
  have cap : 2*n < 2^(demand w+4) := by
    rw [show demand w+4=(demand w+3)+1 by omega, pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_lt_mul_of_pos_right low (by decide)
  exact fast_blocker_impossible primes cap (of_decide_eq_true obstruction) h

#print axioms Erdos396FirstShell.check_masks_sound
#print axioms Erdos396FirstShell.bound_from_checked_masks

end Erdos396FirstShell
