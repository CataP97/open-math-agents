import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime367 : Nat.Prime 367 := by norm_num
private theorem isPrime6607 : Nat.Prime 6607 := by
  refine Erdos396Eighteen.check_prime 6607 3 13 [(2, 1), (3, 2), (367, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime367
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime66071 : Nat.Prime 66071 := by
  refine Erdos396Eighteen.check_prime 66071 22 17 [(2, 1), (5, 1), (6607, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime6607
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1327 : Nat.Prime 1327 := by norm_num
private theorem isPrime63697 : Nat.Prime 63697 := by
  refine Erdos396Eighteen.check_prime 63697 5 16 [(2, 4), (3, 1), (1327, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1327
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime293 : Nat.Prime 293 := by norm_num
private theorem isPrime89659 : Nat.Prime 89659 := by
  refine Erdos396Eighteen.check_prime 89659 10 17 [(2, 1), (3, 2), (17, 1), (293, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime17
    · exact isPrime293
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime163 : Nat.Prime 163 := by norm_num
private theorem isPrime73351 : Nat.Prime 73351 := by
  refine Erdos396Eighteen.check_prime 73351 3 17 [(2, 1), (3, 2), (5, 2), (163, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime163
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1871 : Nat.Prime 1871 := by norm_num
private theorem isPrime89809 : Nat.Prime 89809 := by
  refine Erdos396Eighteen.check_prime 89809 7 17 [(2, 4), (3, 1), (1871, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1871
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime383 : Nat.Prime 383 := by norm_num
private theorem isPrime62047 : Nat.Prime 62047 := by
  refine Erdos396Eighteen.check_prime 62047 3 16 [(2, 1), (3, 4), (383, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime383
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime47 : Nat.Prime 47 := by norm_num
private theorem isPrime479 : Nat.Prime 479 := by norm_num
private theorem isPrime90053 : Nat.Prime 90053 := by
  refine Erdos396Eighteen.check_prime 90053 2 17 [(2, 2), (47, 1), (479, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime47
    · exact isPrime479
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime89 : Nat.Prime 89 := by norm_num
private theorem isPrime168211 : Nat.Prime 168211 := by
  refine Erdos396Eighteen.check_prime 168211 15 18 [(2, 1), (3, 3), (5, 1), (7, 1), (89, 1)]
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

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime1607 : Nat.Prime 1607 := by norm_num
private theorem isPrime70709 : Nat.Prime 70709 := by
  refine Erdos396Eighteen.check_prime 70709 2 17 [(2, 2), (11, 1), (1607, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime11
    · exact isPrime1607
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime149 : Nat.Prime 149 := by norm_num
private theorem isPrime7451 : Nat.Prime 7451 := by
  refine Erdos396Eighteen.check_prime 7451 2 13 [(2, 1), (5, 2), (149, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime149
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime89413 : Nat.Prime 89413 := by
  refine Erdos396Eighteen.check_prime 89413 2 17 [(2, 2), (3, 1), (7451, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7451
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime8443 : Nat.Prime 8443 := by
  refine Erdos396Eighteen.check_prime 8443 2 14 [(2, 1), (3, 2), (7, 1), (67, 1)]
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

private theorem isPrime33773 : Nat.Prime 33773 := by
  refine Erdos396Eighteen.check_prime 33773 2 16 [(2, 2), (8443, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime8443
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime67547 : Nat.Prime 67547 := by
  refine Erdos396Eighteen.check_prime 67547 2 17 [(2, 1), (33773, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime33773
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime349 : Nat.Prime 349 := by norm_num
private theorem isPrime81667 : Nat.Prime 81667 := by
  refine Erdos396Eighteen.check_prime 81667 3 17 [(2, 1), (3, 2), (13, 1), (349, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime13
    · exact isPrime349
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2833 : Nat.Prime 2833 := by norm_num
private theorem isPrime67993 : Nat.Prime 67993 := by
  refine Erdos396Eighteen.check_prime 67993 5 17 [(2, 3), (3, 1), (2833, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2833
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime83641 : Nat.Prime 83641 := by
  refine Erdos396Eighteen.check_prime 83641 7 17 [(2, 3), (3, 1), (5, 1), (17, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime17
    · exact isPrime41
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime3767 : Nat.Prime 3767 := by norm_num
private theorem isPrime67807 : Nat.Prime 67807 := by
  refine Erdos396Eighteen.check_prime 67807 3 17 [(2, 1), (3, 2), (3767, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime3767
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime617 : Nat.Prime 617 := by norm_num
private theorem isPrime4937 : Nat.Prime 4937 := by
  refine Erdos396Eighteen.check_prime 4937 3 13 [(2, 3), (617, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime617
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime88867 : Nat.Prime 88867 := by
  refine Erdos396Eighteen.check_prime 88867 2 17 [(2, 1), (3, 2), (4937, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime4937
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5171 : Nat.Prime 5171 := by
  refine Erdos396Eighteen.check_prime 5171 2 13 [(2, 1), (5, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime47
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime62053 : Nat.Prime 62053 := by
  refine Erdos396Eighteen.check_prime 62053 2 16 [(2, 2), (3, 1), (5171, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5171
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime229 : Nat.Prime 229 := by norm_num
private theorem isPrime70991 : Nat.Prime 70991 := by
  refine Erdos396Eighteen.check_prime 70991 7 17 [(2, 1), (5, 1), (31, 1), (229, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime31
    · exact isPrime229
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime3257 : Nat.Prime 3257 := by norm_num
private theorem isPrime280103 : Nat.Prime 280103 := by
  refine Erdos396Eighteen.check_prime 280103 5 19 [(2, 1), (43, 1), (3257, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime43
    · exact isPrime3257
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1087 : Nat.Prime 1087 := by norm_num
private theorem isPrime84787 : Nat.Prime 84787 := by
  refine Erdos396Eighteen.check_prime 84787 2 17 [(2, 1), (3, 1), (13, 1), (1087, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime13
    · exact isPrime1087
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2287 : Nat.Prime 2287 := by norm_num
private theorem isPrime64037 : Nat.Prime 64037 := by
  refine Erdos396Eighteen.check_prime 64037 2 16 [(2, 2), (7, 1), (2287, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime2287
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints02 : List ℕ :=
  [1861220093, 1872755519, 1874321404, 1874851567, 1874852701, 1874852702, 1875308543, 1876344319, 1876393726, 1876393727, 1876687583, 1876778879, 1876928509, 1877932671, 1877966687, 1878242303, 1878457342, 1878457343, 1878470654, 1878654589, 1878776828, 1878930943, 1878964733, 1878973663]

theorem large_w28_excluded_02 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints02) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints02, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime66071 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1861220093 % 66071 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime63697 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1872755519 % 63697 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime89659 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1874321404 % 89659 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime73351 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1874851567 % 73351 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime89809 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1874852701 % 89809 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime89809 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1874852702 % 89809 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62047 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1875308543 % 62047 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime90053 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876344319 % 90053 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime168211 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876393726 % 168211 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime168211 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876393727 % 168211 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime70709 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876687583 % 70709 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime89413 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876778879 % 89413 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67547 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1876928509 % 67547 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime81667 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1877932671 % 81667 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67993 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1877966687 % 67993 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime83641 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878242303 % 83641 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67807 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878457342 % 67807 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67807 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878457343 % 67807 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime88867 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878470654 % 88867 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime62053 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878654589 % 62053 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime70991 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878776828 % 70991 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime280103 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878930943 % 280103 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime84787 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878964733 % 84787 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime64037 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 1878973663 % 64037 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_02
