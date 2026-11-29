import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime571 : Nat.Prime 571 := by norm_num
private theorem isPrime74231 : Nat.Prime 74231 := by
  refine Erdos396Eighteen.check_prime 74231 11 17 [(2, 1), (5, 1), (13, 1), (571, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime13
    · exact isPrime571
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime271 : Nat.Prime 271 := by norm_num
private theorem isPrime64499 : Nat.Prime 64499 := by
  refine Erdos396Eighteen.check_prime 64499 2 16 [(2, 1), (7, 1), (17, 1), (271, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime17
    · exact isPrime271
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime73 : Nat.Prime 73 := by norm_num
private theorem isPrime6133 : Nat.Prime 6133 := by
  refine Erdos396Eighteen.check_prime 6133 5 13 [(2, 2), (3, 1), (7, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime73
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime61331 : Nat.Prime 61331 := by
  refine Erdos396Eighteen.check_prime 61331 2 16 [(2, 1), (5, 1), (6133, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime6133
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1549 : Nat.Prime 1549 := by norm_num
private theorem isPrime61961 : Nat.Prime 61961 := by
  refine Erdos396Eighteen.check_prime 61961 3 16 [(2, 3), (5, 1), (1549, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1549
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime1559 : Nat.Prime 1559 := by norm_num
private theorem isPrime68597 : Nat.Prime 68597 := by
  refine Erdos396Eighteen.check_prime 68597 2 17 [(2, 2), (11, 1), (1559, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime1559
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime167 : Nat.Prime 167 := by norm_num
private theorem isPrime143287 : Nat.Prime 143287 := by
  refine Erdos396Eighteen.check_prime 143287 7 18 [(2, 1), (3, 1), (11, 1), (13, 1), (167, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime13
    · exact isPrime167
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime89 : Nat.Prime 89 := by norm_num
private theorem isPrime82237 : Nat.Prime 82237 := by
  refine Erdos396Eighteen.check_prime 82237 5 17 [(2, 2), (3, 1), (7, 1), (11, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime11
    · exact isPrime89
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime71341 : Nat.Prime 71341 := by
  refine Erdos396Eighteen.check_prime 71341 6 17 [(2, 2), (3, 1), (5, 1), (29, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime29
    · exact isPrime41
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime353 : Nat.Prime 353 := by norm_num
private theorem isPrime67777 : Nat.Prime 67777 := by
  refine Erdos396Eighteen.check_prime 67777 5 17 [(2, 6), (3, 1), (353, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime353
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime8429 : Nat.Prime 8429 := by
  refine Erdos396Eighteen.check_prime 8429 2 14 [(2, 2), (7, 2), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime43
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67433 : Nat.Prime 67433 := by
  refine Erdos396Eighteen.check_prime 67433 3 17 [(2, 3), (8429, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime8429
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime1327 : Nat.Prime 1327 := by norm_num
private theorem isPrime151279 : Nat.Prime 151279 := by
  refine Erdos396Eighteen.check_prime 151279 3 18 [(2, 1), (3, 1), (19, 1), (1327, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
    · exact isPrime1327
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3793 : Nat.Prime 3793 := by norm_num
private theorem isPrime91033 : Nat.Prime 91033 := by
  refine Erdos396Eighteen.check_prime 91033 5 17 [(2, 3), (3, 1), (3793, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3793
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime163 : Nat.Prime 163 := by norm_num
private theorem isPrime15649 : Nat.Prime 15649 := by
  refine Erdos396Eighteen.check_prime 15649 11 14 [(2, 5), (3, 1), (163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime163
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime62597 : Nat.Prime 62597 := by
  refine Erdos396Eighteen.check_prime 62597 2 16 [(2, 2), (15649, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime15649
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime127 : Nat.Prime 127 := by norm_num
private theorem isPrime81281 : Nat.Prime 81281 := by
  refine Erdos396Eighteen.check_prime 81281 3 17 [(2, 7), (5, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime127
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime37 : Nat.Prime 37 := by norm_num
private theorem isPrime75629 : Nat.Prime 75629 := by
  refine Erdos396Eighteen.check_prime 75629 2 17 [(2, 2), (7, 1), (37, 1), (73, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime37
    · exact isPrime73
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime59 : Nat.Prime 59 := by norm_num
private theorem isPrime131 : Nat.Prime 131 := by norm_num
private theorem isPrime77291 : Nat.Prime 77291 := by
  refine Erdos396Eighteen.check_prime 77291 2 17 [(2, 1), (5, 1), (59, 1), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime59
    · exact isPrime131
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2843 : Nat.Prime 2843 := by norm_num
private theorem isPrime289987 : Nat.Prime 289987 := by
  refine Erdos396Eighteen.check_prime 289987 2 19 [(2, 1), (3, 1), (17, 1), (2843, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime2843
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1777 : Nat.Prime 1777 := by norm_num
private theorem isPrime71081 : Nat.Prime 71081 := by
  refine Erdos396Eighteen.check_prime 71081 3 17 [(2, 3), (5, 1), (1777, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1777
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime61 : Nat.Prime 61 := by norm_num
private theorem isPrime101 : Nat.Prime 101 := by norm_num
private theorem isPrime12323 : Nat.Prime 12323 := by
  refine Erdos396Eighteen.check_prime 12323 2 14 [(2, 1), (61, 1), (101, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime61
    · exact isPrime101
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime73939 : Nat.Prime 73939 := by
  refine Erdos396Eighteen.check_prime 73939 2 17 [(2, 1), (3, 1), (12323, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime12323
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints01 : List ℕ :=
  [1744502749, 1744633471, 1744682974, 1744697853, 1744697854, 1744764703, 1744805821, 1744805822, 1744805823, 1793588991, 1803286463, 1803545983, 1807743869, 1840762879, 1842872063, 1844420606, 1844428479, 1844440061, 1844440062, 1844440063, 1845477213, 1845477295, 1853579263, 1860157373]

theorem large_w28_excluded_01 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints01) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints01, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime74231 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744502749 % 74231 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime64499 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744633471 % 64499 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime61331 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744682974 % 61331 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime61961 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744697853 % 61961 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime61961 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744697854 % 61961 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime68597 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744764703 % 68597 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime143287 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744805821 % 143287 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime143287 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744805822 % 143287 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime143287 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1744805823 % 143287 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime82237 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1793588991 % 82237 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71341 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1803286463 % 71341 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67777 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1803545983 % 67777 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67433 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1807743869 % 67433 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime151279 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1840762879 % 151279 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime91033 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1842872063 % 91033 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62597 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1844420606 % 62597 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81281 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1844428479 % 81281 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime75629 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1844440061 % 75629 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime75629 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1844440062 % 75629 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime75629 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1844440063 % 75629 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime77291 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1845477213 % 77291 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime289987 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1845477295 % 289987 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71081 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1853579263 % 71081 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime73939 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1860157373 % 73939 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_01
