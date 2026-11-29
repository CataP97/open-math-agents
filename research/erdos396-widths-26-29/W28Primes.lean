import WitnessPrefixes

/-! The prime witnesses used at width 28. -/

namespace Erdos396FirstShell

def w28Primes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 67, 71, 73, 79, 89, 97, 103, 107, 109, 113, 131, 137, 139, 151, 157, 179, 181, 191, 193, 197, 199, 211, 233, 239, 257, 281, 283, 307, 331, 347, 349, 367, 397, 419, 421, 443, 503, 541, 569, 883, 1009, 1213, 1229, 2003, 2161, 2617]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem w28_primes_certified : ∀ p∈w28Primes, p.Prime ∧ 2≤p := by
  decide +kernel

end Erdos396FirstShell

#print axioms Erdos396FirstShell.w28_primes_certified
