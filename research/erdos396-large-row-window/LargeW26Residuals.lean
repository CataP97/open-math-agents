import LargeW26Part00
import LargeW26Part01
import LargeW26Part02

/-! All published hard sixth-shell endpoints at width 26. -/

namespace Erdos396FirstShell

def sixthResidualEndpoints26 : List ℕ :=
  largeW26Endpoints00 ++ largeW26Endpoints01 ++ largeW26Endpoints02

theorem sixth_large_residuals_excluded_26 {n W : ℕ} (wide : 26 ≤ W) (member : n ∈ sixthResidualEndpoints26) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [sixthResidualEndpoints26, List.mem_append, or_assoc] at member
  rcases member with h | h | h
  · exact large_w26_excluded_00 wide h
  · exact large_w26_excluded_01 wide h
  · exact large_w26_excluded_02 wide h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.sixth_large_residuals_excluded_26
