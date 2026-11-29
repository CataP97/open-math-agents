import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime63649 : Nat.Prime 63649 := by
  refine Erdos396Eighteen.check_prime 63649 7 16 [(2, 5), (3, 2), (13, 1), (17, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime13
    · exact isPrime17
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime37 : Nat.Prime 37 := by norm_num
private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime44549 : Nat.Prime 44549 := by
  refine Erdos396Eighteen.check_prime 44549 2 16 [(2, 2), (7, 1), (37, 1), (43, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime37
    · exact isPrime43
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime983 : Nat.Prime 983 := by norm_num
private theorem isPrime88471 : Nat.Prime 88471 := by
  refine Erdos396Eighteen.check_prime 88471 11 17 [(2, 1), (3, 2), (5, 1), (983, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime983
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime48779 : Nat.Prime 48779 := by
  refine Erdos396Eighteen.check_prime 48779 2 16 [(2, 1), (29, 3)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime29
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime47 : Nat.Prime 47 := by norm_num
private theorem isPrime49633 : Nat.Prime 49633 := by
  refine Erdos396Eighteen.check_prime 49633 5 16 [(2, 5), (3, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime47
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime59 : Nat.Prime 59 := by norm_num
private theorem isPrime33749 : Nat.Prime 33749 := by
  refine Erdos396Eighteen.check_prime 33749 2 16 [(2, 2), (11, 1), (13, 1), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime13
    · exact isPrime59
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67499 : Nat.Prime 67499 := by
  refine Erdos396Eighteen.check_prime 67499 2 17 [(2, 1), (33749, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime33749
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime149 : Nat.Prime 149 := by norm_num
private theorem isPrime62581 : Nat.Prime 62581 := by
  refine Erdos396Eighteen.check_prime 62581 2 16 [(2, 2), (3, 1), (5, 1), (7, 1), (149, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime7
    · exact isPrime149
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1447 : Nat.Prime 1447 := by norm_num
private theorem isPrime49199 : Nat.Prime 49199 := by
  refine Erdos396Eighteen.check_prime 49199 13 16 [(2, 1), (17, 1), (1447, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime1447
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1291 : Nat.Prime 1291 := by norm_num
private theorem isPrime46477 : Nat.Prime 46477 := by
  refine Erdos396Eighteen.check_prime 46477 2 16 [(2, 2), (3, 2), (1291, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1291
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1063 : Nat.Prime 1063 := by norm_num
private theorem isPrime119057 : Nat.Prime 119057 := by
  refine Erdos396Eighteen.check_prime 119057 5 17 [(2, 4), (7, 1), (1063, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime1063
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime58369 : Nat.Prime 58369 := by
  refine Erdos396Eighteen.check_prime 58369 7 16 [(2, 10), (3, 1), (19, 1)]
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

private theorem isPrime461 : Nat.Prime 461 := by norm_num
private theorem isPrime258161 : Nat.Prime 258161 := by
  refine Erdos396Eighteen.check_prime 258161 3 18 [(2, 4), (5, 1), (7, 1), (461, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime7
    · exact isPrime461
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime103 : Nat.Prime 103 := by norm_num
private theorem isPrime51913 : Nat.Prime 51913 := by
  refine Erdos396Eighteen.check_prime 51913 10 16 [(2, 3), (3, 2), (7, 1), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime103
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime127 : Nat.Prime 127 := by norm_num
private theorem isPrime53849 : Nat.Prime 53849 := by
  refine Erdos396Eighteen.check_prime 53849 3 16 [(2, 3), (53, 1), (127, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime53
    · exact isPrime127
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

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

private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime463 : Nat.Prime 463 := by norm_num
private theorem isPrime57413 : Nat.Prime 57413 := by
  refine Erdos396Eighteen.check_prime 57413 2 16 [(2, 2), (31, 1), (463, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime31
    · exact isPrime463
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1481 : Nat.Prime 1481 := by norm_num
private theorem isPrime74051 : Nat.Prime 74051 := by
  refine Erdos396Eighteen.check_prime 74051 6 17 [(2, 1), (5, 2), (1481, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1481
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime487 : Nat.Prime 487 := by norm_num
private theorem isPrime4871 : Nat.Prime 4871 := by
  refine Erdos396Eighteen.check_prime 4871 11 13 [(2, 1), (5, 1), (487, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime487
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime9743 : Nat.Prime 9743 := by
  refine Erdos396Eighteen.check_prime 9743 5 14 [(2, 1), (4871, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime4871
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime136403 : Nat.Prime 136403 := by
  refine Erdos396Eighteen.check_prime 136403 2 18 [(2, 1), (7, 1), (9743, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime9743
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime191 : Nat.Prime 191 := by norm_num
private theorem isPrime153947 : Nat.Prime 153947 := by
  refine Erdos396Eighteen.check_prime 153947 2 18 [(2, 1), (13, 1), (31, 1), (191, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime13
    · exact isPrime31
    · exact isPrime191
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime65437 : Nat.Prime 65437 := by
  refine Erdos396Eighteen.check_prime 65437 6 16 [(2, 2), (3, 1), (7, 1), (19, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime19
    · exact isPrime41
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints00 : List ℕ :=
  [938377213, 938377214, 989789694, 989789695, 1004322815, 1030749055, 1031274494, 1052241917, 1060372478, 1063239614, 1071480767, 1071513023, 1072938974, 1291321343, 1342158719, 1400827903, 1542963165, 1542963166, 1542963167, 1606932479, 1609498493, 1609555421, 1677714431, 1743634303]

theorem large_w28_excluded_00 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints00) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints00, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime63649 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 938377213 % 63649 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime63649 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 938377214 % 63649 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime44549 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 989789694 % 44549 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime44549 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 989789695 % 44549 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime88471 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1004322815 % 88471 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime48779 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1030749055 % 48779 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime49633 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1031274494 % 49633 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67499 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1052241917 % 67499 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62581 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1060372478 % 62581 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime49199 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1063239614 % 49199 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime46477 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1071480767 % 46477 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime119057 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1071513023 % 119057 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime58369 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1072938974 % 58369 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime258161 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1291321343 % 258161 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime51913 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1342158719 % 51913 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime53849 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1400827903 % 53849 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71341 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1542963165 % 71341 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71341 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1542963166 % 71341 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71341 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1542963167 % 71341 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime57413 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1606932479 % 57413 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime74051 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1609498493 % 74051 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime136403 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1609555421 % 136403 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime153947 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1677714431 % 153947 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65437 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1743634303 % 65437 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_00
