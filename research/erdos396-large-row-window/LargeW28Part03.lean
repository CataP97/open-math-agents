import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime443 : Nat.Prime 443 := by norm_num
private theorem isPrime14177 : Nat.Prime 14177 := by
  refine Erdos396Eighteen.check_prime 14177 3 14 [(2, 5), (443, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime443
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime113417 : Nat.Prime 113417 := by
  refine Erdos396Eighteen.check_prime 113417 3 17 [(2, 3), (14177, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime14177
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime109 : Nat.Prime 109 := by norm_num
private theorem isPrime9811 : Nat.Prime 9811 := by
  refine Erdos396Eighteen.check_prime 9811 3 14 [(2, 1), (3, 2), (5, 1), (109, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime109
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime176599 : Nat.Prime 176599 := by
  refine Erdos396Eighteen.check_prime 176599 3 18 [(2, 1), (3, 2), (9811, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime9811
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime113 : Nat.Prime 113 := by norm_num
private theorem isPrime67801 : Nat.Prime 67801 := by
  refine Erdos396Eighteen.check_prime 67801 11 17 [(2, 3), (3, 1), (5, 2), (113, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime113
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime284833 : Nat.Prime 284833 := by
  refine Erdos396Eighteen.check_prime 284833 7 19 [(2, 5), (3, 2), (23, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime23
    · exact isPrime43
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1801 : Nat.Prime 1801 := by norm_num
private theorem isPrime21613 : Nat.Prime 21613 := by
  refine Erdos396Eighteen.check_prime 21613 2 15 [(2, 2), (3, 1), (1801, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1801
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime86453 : Nat.Prime 86453 := by
  refine Erdos396Eighteen.check_prime 86453 2 17 [(2, 2), (21613, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime21613
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime71 : Nat.Prime 71 := by norm_num
private theorem isPrime18461 : Nat.Prime 18461 := by
  refine Erdos396Eighteen.check_prime 18461 2 15 [(2, 2), (5, 1), (13, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime13
    · exact isPrime71
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime36923 : Nat.Prime 36923 := by
  refine Erdos396Eighteen.check_prime 36923 2 16 [(2, 1), (18461, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime18461
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime73847 : Nat.Prime 73847 := by
  refine Erdos396Eighteen.check_prime 73847 5 17 [(2, 1), (36923, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime36923
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime421 : Nat.Prime 421 := by norm_num
private theorem isPrime80833 : Nat.Prime 80833 := by
  refine Erdos396Eighteen.check_prime 80833 5 17 [(2, 6), (3, 1), (421, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime421
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1129 : Nat.Prime 1129 := by norm_num
private theorem isPrime67741 : Nat.Prime 67741 := by
  refine Erdos396Eighteen.check_prime 67741 6 17 [(2, 2), (3, 1), (5, 1), (1129, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime1129
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2609 : Nat.Prime 2609 := by norm_num
private theorem isPrime62617 : Nat.Prime 62617 := by
  refine Erdos396Eighteen.check_prime 62617 5 16 [(2, 3), (3, 1), (2609, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2609
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime3323 : Nat.Prime 3323 := by norm_num
private theorem isPrime445283 : Nat.Prime 445283 := by
  refine Erdos396Eighteen.check_prime 445283 2 19 [(2, 1), (67, 1), (3323, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime67
    · exact isPrime3323
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime683 : Nat.Prime 683 := by norm_num
private theorem isPrime77863 : Nat.Prime 77863 := by
  refine Erdos396Eighteen.check_prime 77863 5 17 [(2, 1), (3, 1), (19, 1), (683, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
    · exact isPrime683
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime1489 : Nat.Prime 1489 := by norm_num
private theorem isPrime62539 : Nat.Prime 62539 := by
  refine Erdos396Eighteen.check_prime 62539 2 16 [(2, 1), (3, 1), (7, 1), (1489, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime1489
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime499 : Nat.Prime 499 := by norm_num
private theorem isPrime133733 : Nat.Prime 133733 := by
  refine Erdos396Eighteen.check_prime 133733 2 18 [(2, 2), (67, 1), (499, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime67
    · exact isPrime499
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime139 : Nat.Prime 139 := by norm_num
private theorem isPrime95911 : Nat.Prime 95911 := by
  refine Erdos396Eighteen.check_prime 95911 3 17 [(2, 1), (3, 1), (5, 1), (23, 1), (139, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime23
    · exact isPrime139
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime79 : Nat.Prime 79 := by norm_num
private theorem isPrime120871 : Nat.Prime 120871 := by
  refine Erdos396Eighteen.check_prime 120871 3 17 [(2, 1), (3, 2), (5, 1), (17, 1), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime17
    · exact isPrime79
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3371 : Nat.Prime 3371 := by norm_num
private theorem isPrime128099 : Nat.Prime 128099 := by
  refine Erdos396Eighteen.check_prime 128099 2 17 [(2, 1), (19, 1), (3371, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime19
    · exact isPrime3371
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime167 : Nat.Prime 167 := by norm_num
private theorem isPrime113227 : Nat.Prime 113227 := by
  refine Erdos396Eighteen.check_prime 113227 3 17 [(2, 1), (3, 1), (113, 1), (167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime113
    · exact isPrime167
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime263 : Nat.Prime 263 := by norm_num
private theorem isPrime5261 : Nat.Prime 5261 := by
  refine Erdos396Eighteen.check_prime 5261 2 13 [(2, 2), (5, 1), (263, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime263
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime42089 : Nat.Prime 42089 := by
  refine Erdos396Eighteen.check_prime 42089 3 16 [(2, 3), (5261, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime5261
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime84179 : Nat.Prime 84179 := by
  refine Erdos396Eighteen.check_prime 84179 2 17 [(2, 1), (42089, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime42089
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime13633 : Nat.Prime 13633 := by
  refine Erdos396Eighteen.check_prime 13633 5 14 [(2, 6), (3, 1), (71, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime71
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime81799 : Nat.Prime 81799 := by
  refine Erdos396Eighteen.check_prime 81799 3 17 [(2, 1), (3, 1), (13633, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime13633
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime211 : Nat.Prime 211 := by norm_num
private theorem isPrime93263 : Nat.Prime 93263 := by
  refine Erdos396Eighteen.check_prime 93263 5 17 [(2, 1), (13, 1), (17, 1), (211, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime13
    · exact isPrime17
    · exact isPrime211
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints03 : List ℕ :=
  [1878979454, 1879013373, 1879013374, 1879036924, 1879043324, 1912340383, 1936711423, 1944841983, 1944911869, 1944911870, 1945698047, 1945886717, 1946107838, 1946151167, 1962932990, 1973944318, 1973944319, 1979513853, 1979513854, 1979513855, 1979547644, 2004217823, 2004811709, 2006646719]

theorem large_w28_excluded_03 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints03) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints03, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime113417 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878979454 % 113417 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime176599 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1879013373 % 176599 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime176599 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1879013374 % 176599 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67801 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1879036924 % 67801 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime284833 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1879043324 % 284833 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime86453 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1912340383 % 86453 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime73847 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1936711423 % 73847 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime80833 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1944841983 % 80833 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67741 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1944911869 % 67741 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67741 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1944911870 % 67741 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62617 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1945698047 % 62617 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime445283 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1945886717 % 445283 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime77863 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1946107838 % 77863 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62539 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1946151167 % 62539 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime133733 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1962932990 % 133733 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime95911 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1973944318 % 95911 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime120871 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1973944319 % 120871 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime128099 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1979513853 % 128099 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime128099 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1979513854 % 128099 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime128099 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1979513855 % 128099 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime113227 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1979547644 % 113227 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime84179 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2004217823 % 84179 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81799 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2004811709 % 81799 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime93263 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2006646719 % 93263 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_03
