import MaskChecks

/-! Direct mask certificates for widths nineteen and twenty. -/

namespace Erdos396FirstShell

open Finset

def primeMask19 : Finset ℕ :=
  {3,5,7,13,43,59,71,73,103,107,113,251}

def primeMask20 : Finset ℕ :=
  {3,5,7,11,13,23,37,43,59,67,71,79,113,163,179,227,239,271,509,823}

private theorem primeMask19_certified : ∀ p ∈ primeMask19, p.Prime ∧ 2 ≤ p := by
  decide +kernel

private theorem primeMask20_certified : ∀ p ∈ primeMask20, p.Prime ∧ 2 ≤ p := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14000000 in
theorem width19_mask_test :
    checkMasks (fun n => decide (fastBlocked primeMask19 (demand 19+4) 19 n))
      (demand 19+3) 3 (2^(demand 19+3)-1) = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 14000000 in
theorem width20_mask_test :
    checkMasks (fun n => decide (fastBlocked primeMask20 (demand 20+4) 20 n))
      (demand 20+3) 3 (2^(demand 20+3)-1) = true := by
  decide +kernel

theorem width19_mask_bound {n : ℕ} (h : n.descFactorial 19 ∣ n.centralBinom) :
    2^(demand 19+3) ≤ n :=
  bound_from_checked_masks primeMask19_certified width19_mask_test h

theorem width20_mask_bound {n : ℕ} (h : n.descFactorial 20 ∣ n.centralBinom) :
    2^(demand 20+3) ≤ n :=
  bound_from_checked_masks primeMask20_certified width20_mask_test h

theorem width21_mask_bound {n : ℕ} (h : n.descFactorial 21 ∣ n.centralBinom) :
    2^(demand 21+3) ≤ n := by
  have drop : n.descFactorial 20 ∣ n.descFactorial 21 := by
    change _ ∣ n.descFactorial (20+1)
    rw [Nat.descFactorial_succ]
    exact dvd_mul_left _ _
  have same : demand 21 = demand 20 := by decide +kernel
  rw [same]
  exact width20_mask_bound (drop.trans h)

#print axioms Erdos396FirstShell.width19_mask_test
#print axioms Erdos396FirstShell.width20_mask_test
#print axioms Erdos396FirstShell.width19_mask_bound
#print axioms Erdos396FirstShell.width20_mask_bound
#print axioms Erdos396FirstShell.width21_mask_bound

end Erdos396FirstShell
