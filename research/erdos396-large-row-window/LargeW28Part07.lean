import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime3061 : Nat.Prime 3061 := by norm_num
private theorem isPrime67343 : Nat.Prime 67343 := by
  refine Erdos396Eighteen.check_prime 67343 5 17 [(2, 1), (11, 1), (3061, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime3061
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime271 : Nat.Prime 271 := by norm_num
private theorem isPrime94309 : Nat.Prime 94309 := by
  refine Erdos396Eighteen.check_prime 94309 6 17 [(2, 2), (3, 1), (29, 1), (271, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime29
    · exact isPrime271
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime113 : Nat.Prime 113 := by norm_num
private theorem isPrime32771 : Nat.Prime 32771 := by
  refine Erdos396Eighteen.check_prime 32771 2 16 [(2, 1), (5, 1), (29, 1), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime29
    · exact isPrime113
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime65543 : Nat.Prime 65543 := by
  refine Erdos396Eighteen.check_prime 65543 5 17 [(2, 1), (32771, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime32771
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime433 : Nat.Prime 433 := by norm_num
private theorem isPrime14723 : Nat.Prime 14723 := by
  refine Erdos396Eighteen.check_prime 14723 2 14 [(2, 1), (17, 1), (433, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime433
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime88339 : Nat.Prime 88339 := by
  refine Erdos396Eighteen.check_prime 88339 3 17 [(2, 1), (3, 1), (14723, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime14723
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime16927 : Nat.Prime 16927 := by
  refine Erdos396Eighteen.check_prime 16927 6 15 [(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime13
    · exact isPrime31
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67709 : Nat.Prime 67709 := by
  refine Erdos396Eighteen.check_prime 67709 2 17 [(2, 2), (16927, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime16927
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime2927 : Nat.Prime 2927 := by norm_num
private theorem isPrime76103 : Nat.Prime 76103 := by
  refine Erdos396Eighteen.check_prime 76103 5 17 [(2, 1), (13, 1), (2927, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime13
    · exact isPrime2927
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime101 : Nat.Prime 101 := by norm_num
private theorem isPrime80599 : Nat.Prime 80599 := by
  refine Erdos396Eighteen.check_prime 80599 3 17 [(2, 1), (3, 1), (7, 1), (19, 1), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime19
    · exact isPrime101
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime277 : Nat.Prime 277 := by norm_num
private theorem isPrime83101 : Nat.Prime 83101 := by
  refine Erdos396Eighteen.check_prime 83101 2 17 [(2, 2), (3, 1), (5, 2), (277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime277
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3299 : Nat.Prime 3299 := by norm_num
private theorem isPrime65981 : Nat.Prime 65981 := by
  refine Erdos396Eighteen.check_prime 65981 2 17 [(2, 2), (5, 1), (3299, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime3299
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1283 : Nat.Prime 1283 := by norm_num
private theorem isPrime141131 : Nat.Prime 141131 := by
  refine Erdos396Eighteen.check_prime 141131 2 18 [(2, 1), (5, 1), (11, 1), (1283, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime1283
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints07 : List ℕ :=
  [2146692830, 2146692831, 2147038719, 2147057596, 2147057597, 2147167742, 2147390943, 2147398367, 2147399167, 2147412956, 2147412957, 2147412958, 2147412959, 2147417629, 2147449308, 2147449309, 2147449310]

theorem large_w28_excluded_07 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints07) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints07, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime67343 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146692830 % 67343 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67343 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2146692831 % 67343 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime94309 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147038719 % 94309 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65543 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147057596 % 65543 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65543 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147057597 % 65543 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime88339 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147167742 % 88339 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67709 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147390943 % 67709 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime76103 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147398367 % 76103 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime80599 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147399167 % 80599 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime83101 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147412956 % 83101 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime83101 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147412957 % 83101 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime83101 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147412958 % 83101 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime83101 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147412959 % 83101 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65981 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147417629 % 65981 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime141131 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147449308 % 141131 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime141131 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147449309 % 141131 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime141131 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2147449310 % 141131 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_07
