import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-26 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime52259 : Nat.Prime 52259 := by
  refine Erdos396Eighteen.check_prime 52259 2 16 [(2, 1), (17, 1), (29, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime29
    · exact isPrime53
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime131 : Nat.Prime 131 := by norm_num
private theorem isPrime5503 : Nat.Prime 5503 := by
  refine Erdos396Eighteen.check_prime 5503 3 13 [(2, 1), (3, 1), (7, 1), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime131
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime22013 : Nat.Prime 22013 := by
  refine Erdos396Eighteen.check_prime 22013 2 15 [(2, 2), (5503, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime5503
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime44027 : Nat.Prime 44027 := by
  refine Erdos396Eighteen.check_prime 44027 2 16 [(2, 1), (22013, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime22013
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

def largeW26Endpoints02 : List ℕ :=
  [536543162, 536865245]

theorem large_w26_excluded_02 {n W : ℕ} (wide : 26 ≤ W) (member : n ∈ largeW26Endpoints02) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW26Endpoints02, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact large_prime_window_obstruction isPrime52259 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 536543162 % 52259 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime44027 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 536865245 % 44027 < 26) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w26_excluded_02
