import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-26 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime61 : Nat.Prime 61 := by norm_num
private theorem isPrime39041 : Nat.Prime 39041 := by
  refine Erdos396Eighteen.check_prime 39041 3 16 [(2, 7), (5, 1), (61, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime61
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime227 : Nat.Prime 227 := by norm_num
private theorem isPrime39953 : Nat.Prime 39953 := by
  refine Erdos396Eighteen.check_prime 39953 3 16 [(2, 4), (11, 1), (227, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime227
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime233 : Nat.Prime 233 := by norm_num
private theorem isPrime23767 : Nat.Prime 23767 := by
  refine Erdos396Eighteen.check_prime 23767 3 15 [(2, 1), (3, 1), (17, 1), (233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime233
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime337 : Nat.Prime 337 := by norm_num
private theorem isPrime5393 : Nat.Prime 5393 := by
  refine Erdos396Eighteen.check_prime 5393 3 13 [(2, 4), (337, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime337
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime32359 : Nat.Prime 32359 := by
  refine Erdos396Eighteen.check_prime 32359 3 15 [(2, 1), (3, 1), (5393, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5393
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime277 : Nat.Prime 277 := by norm_num
private theorem isPrime23269 : Nat.Prime 23269 := by
  refine Erdos396Eighteen.check_prime 23269 6 15 [(2, 2), (3, 1), (7, 1), (277, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime277
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2213 : Nat.Prime 2213 := by norm_num
private theorem isPrime26557 : Nat.Prime 26557 := by
  refine Erdos396Eighteen.check_prime 26557 2 15 [(2, 2), (3, 1), (2213, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2213
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime89 : Nat.Prime 89 := by norm_num
private theorem isPrime149521 : Nat.Prime 149521 := by
  refine Erdos396Eighteen.check_prime 149521 17 18 [(2, 4), (3, 1), (5, 1), (7, 1), (89, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime7
    · exact isPrime89
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3851 : Nat.Prime 3851 := by norm_num
private theorem isPrime30809 : Nat.Prime 30809 := by
  refine Erdos396Eighteen.check_prime 30809 3 15 [(2, 3), (3851, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime3851
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime37 : Nat.Prime 37 := by norm_num
private theorem isPrime33301 : Nat.Prime 33301 := by
  refine Erdos396Eighteen.check_prime 33301 2 16 [(2, 2), (3, 2), (5, 2), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime37
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime257 : Nat.Prime 257 := by norm_num
private theorem isPrime23131 : Nat.Prime 23131 := by
  refine Erdos396Eighteen.check_prime 23131 3 15 [(2, 1), (3, 2), (5, 1), (257, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime257
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime32833 : Nat.Prime 32833 := by
  refine Erdos396Eighteen.check_prime 32833 5 16 [(2, 6), (3, 3), (19, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime33769 : Nat.Prime 33769 := by
  refine Erdos396Eighteen.check_prime 33769 11 16 [(2, 3), (3, 2), (7, 1), (67, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime67
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime27437 : Nat.Prime 27437 := by
  refine Erdos396Eighteen.check_prime 27437 2 15 [(2, 2), (19, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime19
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime373 : Nat.Prime 373 := by norm_num
private theorem isPrime28349 : Nat.Prime 28349 := by
  refine Erdos396Eighteen.check_prime 28349 2 15 [(2, 2), (19, 1), (373, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime19
    · exact isPrime373
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2557 : Nat.Prime 2557 := by norm_num
private theorem isPrime46027 : Nat.Prime 46027 := by
  refine Erdos396Eighteen.check_prime 46027 2 16 [(2, 1), (3, 2), (2557, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2557
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime269 : Nat.Prime 269 := by norm_num
private theorem isPrime209821 : Nat.Prime 209821 := by
  refine Erdos396Eighteen.check_prime 209821 7 18 [(2, 2), (3, 1), (5, 1), (13, 1), (269, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime13
    · exact isPrime269
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime32117 : Nat.Prime 32117 := by
  refine Erdos396Eighteen.check_prime 32117 2 15 [(2, 2), (7, 1), (31, 1), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime31
    · exact isPrime37
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2017 : Nat.Prime 2017 := by norm_num
private theorem isPrime36307 : Nat.Prime 36307 := by
  refine Erdos396Eighteen.check_prime 36307 2 16 [(2, 1), (3, 2), (2017, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2017
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1103 : Nat.Prime 1103 := by norm_num
private theorem isPrime46327 : Nat.Prime 46327 := by
  refine Erdos396Eighteen.check_prime 46327 3 16 [(2, 1), (3, 1), (7, 1), (1103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime1103
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime223 : Nat.Prime 223 := by norm_num
private theorem isPrime152533 : Nat.Prime 152533 := by
  refine Erdos396Eighteen.check_prime 152533 2 18 [(2, 2), (3, 2), (19, 1), (223, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
    · exact isPrime223
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime137 : Nat.Prime 137 := by norm_num
private theorem isPrime72337 : Nat.Prime 72337 := by
  refine Erdos396Eighteen.check_prime 72337 7 17 [(2, 4), (3, 1), (11, 1), (137, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime137
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1013 : Nat.Prime 1013 := by norm_num
private theorem isPrime30391 : Nat.Prime 30391 := by
  refine Erdos396Eighteen.check_prime 30391 3 15 [(2, 1), (3, 1), (5, 1), (1013, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime1013
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

def largeW26Endpoints00 : List ℕ :=
  [184546814, 192413663, 197123519, 217776095, 224382975, 230620991, 251494334, 256638974, 257949563, 267255583, 314441663, 366967743, 368506367, 385858239, 398455739, 399499198, 399499199, 401044991, 402390494, 419166719, 452717951, 457965563, 457965566, 460849148]

theorem large_w26_excluded_00 {n W : ℕ} (wide : 26 ≤ W) (member : n ∈ largeW26Endpoints00) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW26Endpoints00, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime39041 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 184546814 % 39041 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime39953 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 192413663 % 39953 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime23767 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 197123519 % 23767 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime32359 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 217776095 % 32359 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime23269 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 224382975 % 23269 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime26557 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 230620991 % 26557 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime149521 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 251494334 % 149521 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime30809 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 256638974 % 30809 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime33301 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 257949563 % 33301 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime23131 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 267255583 % 23131 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime32833 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 314441663 % 32833 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime33769 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 366967743 % 33769 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime27437 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 368506367 % 27437 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime28349 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 385858239 % 28349 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime46027 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 398455739 % 46027 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime209821 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 399499198 % 209821 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime209821 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 399499199 % 209821 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime32117 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 401044991 % 32117 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime36307 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 402390494 % 36307 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime46327 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 419166719 % 46327 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime152533 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 452717951 % 152533 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime72337 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 457965563 % 72337 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime72337 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 457965566 % 72337 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime30391 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 460849148 % 30391 < 26) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w26_excluded_00
