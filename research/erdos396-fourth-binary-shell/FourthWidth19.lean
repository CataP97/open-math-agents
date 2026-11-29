import MaskSlack

/-! Kernel checks at width 19 through the fourth binary shell. -/

namespace Erdos396FirstShell

open Finset

private def fourthPrimes19 : Finset ℕ := {3,5,7,11,13,17,23,31,41,47,59,67,73,89,97,113,131,137,149,157,193,199,211,229,251,269,271,283,331,347,353,409,503,509,557,919,1471,1609,2011}

private theorem fourth_primes_19 : ∀ p ∈ fourthPrimes19, p.Prime ∧ 2≤p := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
theorem fourth_mask_test_19 :
    checkMasks (fun n => decide (fastBlocked fourthPrimes19 (demand 19+4+1) 19 n))
      (demand 19+4) 4 (2^(demand 19+4)-1) = true := by
  decide +kernel

theorem fourth_mask_bound_19 {n : ℕ} (h : n.descFactorial 19 ∣ n.centralBinom) :
    2^(demand 19+4) ≤ n :=
  bound_from_mask_slack fourth_primes_19 fourth_mask_test_19 h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.fourth_mask_test_19
#print axioms Erdos396FirstShell.fourth_mask_bound_19
