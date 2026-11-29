import WitnessPrefixes

/-! The prime witnesses used at width 26. -/

namespace Erdos396FirstShell

def w26Primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 109, 127, 131, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 227, 229, 233, 251, 269, 271, 277, 281, 307, 313, 317, 349, 379, 397, 401, 421, 443, 467, 751, 811, 887, 953, 1019, 1259, 1303, 1433, 1511, 2557]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem w26_primes_certified : ∀ p∈w26Primes, p.Prime ∧ 2≤p := by
  decide +kernel

end Erdos396FirstShell

#print axioms Erdos396FirstShell.w26_primes_certified
