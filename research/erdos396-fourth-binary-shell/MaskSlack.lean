import MaskChecks
import Mathlib.Data.Nat.Factorial.BigOperators

/-! General kernel-verifiable binary mask bounds at arbitrary slack. -/

namespace Erdos396FirstShell

open Finset

theorem bound_from_mask_slack {P : Finset ℕ} {w n s : ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 2 ≤ p)
    (checked : checkMasks (fun x => decide (fastBlocked P (demand w+s+1) w x))
      (demand w+s) s (2^(demand w+s)-1) = true)
    (h : n.descFactorial w ∣ n.centralBinom) :
    2^(demand w+s) ≤ n := by
  by_contra! low
  obtain ⟨H, sub, card, val⟩ := missing_bits (binary_demand_le h) low
  have obstruction := check_masks_sound checked sub card
  rw [← val] at obstruction
  have cap : 2*n < 2^(demand w+s+1) := by
    rw [pow_succ, Nat.mul_comm 2 n]
    exact Nat.mul_lt_mul_of_pos_right low (by decide)
  exact fast_blocker_impossible primes cap (of_decide_eq_true obstruction) h

theorem transfer_same_binary_demand {W w s : ℕ} (le : w≤W) (d : demand W=demand w)
    (bound : ∀ {n : ℕ}, n.descFactorial w ∣ n.centralBinom → 2^(demand w+s)≤n)
    {n : ℕ} (h : n.descFactorial W ∣ n.centralBinom) : 2^(demand W+s)≤n := by
  rw [d]
  have drop : n.descFactorial w ∣ n.descFactorial W := by
    simp only [Nat.descFactorial_eq_prod_range]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono le)
  exact bound (drop.trans h)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.bound_from_mask_slack
#print axioms Erdos396FirstShell.transfer_same_binary_demand
