import PathProfileData

namespace Erdos1052Row47Paths
open Finset

def completeCap (L : Finset ℕ) : ℚ :=
  (∑ r∈L,(scaled (4-ternary L) r:ℚ)/1000000)+
    2*(paidSlack L:ℚ)/600+1/1024+1/10000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem complete_profiles : ∀ L ∈ smallCandidates.powerset, ternary L ≤ 4 → other L ≤ 1 →
    2^15*(∏ r∈L,(r+1)) < 34263*(∏ r∈L,r) →
    completeCap L < threshold := by decide +kernel

end Erdos1052Row47Paths

#print axioms Erdos1052Row47Paths.complete_profiles
