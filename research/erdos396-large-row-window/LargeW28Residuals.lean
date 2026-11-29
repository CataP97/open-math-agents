import LargeW28Part00
import LargeW28Part01
import LargeW28Part02
import LargeW28Part03
import LargeW28Part04
import LargeW28Part05
import LargeW28Part06
import LargeW28Part07

/-! All published hard sixth-shell endpoints at width 28. -/

namespace Erdos396FirstShell

def sixthResidualEndpoints28 : List ℕ :=
  largeW28Endpoints00 ++ largeW28Endpoints01 ++ largeW28Endpoints02 ++ largeW28Endpoints03 ++
  largeW28Endpoints04 ++ largeW28Endpoints05 ++ largeW28Endpoints06 ++ largeW28Endpoints07

theorem sixth_large_residuals_excluded_28 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ sixthResidualEndpoints28) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [sixthResidualEndpoints28, List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact large_w28_excluded_00 wide h
  · exact large_w28_excluded_01 wide h
  · exact large_w28_excluded_02 wide h
  · exact large_w28_excluded_03 wide h
  · exact large_w28_excluded_04 wide h
  · exact large_w28_excluded_05 wide h
  · exact large_w28_excluded_06 wide h
  · exact large_w28_excluded_07 wide h

end Erdos396FirstShell

#print axioms Erdos396FirstShell.sixth_large_residuals_excluded_28
