import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-26 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime2803 : Nat.Prime 2803 := by norm_num
private theorem isPrime33637 : Nat.Prime 33637 := by
  refine Erdos396Eighteen.check_prime 33637 2 16 [(2, 2), (3, 1), (2803, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2803
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime491 : Nat.Prime 491 := by norm_num
private theorem isPrime35353 : Nat.Prime 35353 := by
  refine Erdos396Eighteen.check_prime 35353 5 16 [(2, 3), (3, 2), (491, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime491
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime1993 : Nat.Prime 1993 := by norm_num
private theorem isPrime67763 : Nat.Prime 67763 := by
  refine Erdos396Eighteen.check_prime 67763 2 17 [(2, 1), (17, 1), (1993, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime17
    · exact isPrime1993
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime131 : Nat.Prime 131 := by norm_num
private theorem isPrime33013 : Nat.Prime 33013 := by
  refine Erdos396Eighteen.check_prime 33013 5 16 [(2, 2), (3, 2), (7, 1), (131, 1)]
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

private theorem isPrime193 : Nat.Prime 193 := by norm_num
private theorem isPrime31267 : Nat.Prime 31267 := by
  refine Erdos396Eighteen.check_prime 31267 2 15 [(2, 1), (3, 4), (193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime193
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime1663 : Nat.Prime 1663 := by norm_num
private theorem isPrime16631 : Nat.Prime 16631 := by
  refine Erdos396Eighteen.check_prime 16631 19 15 [(2, 1), (5, 1), (1663, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1663
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime99787 : Nat.Prime 99787 := by
  refine Erdos396Eighteen.check_prime 99787 2 17 [(2, 1), (3, 1), (16631, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime16631
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime103 : Nat.Prime 103 := by norm_num
private theorem isPrime47381 : Nat.Prime 47381 := by
  refine Erdos396Eighteen.check_prime 47381 2 16 [(2, 2), (5, 1), (23, 1), (103, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime23
    · exact isPrime103
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime541 : Nat.Prime 541 := by norm_num
private theorem isPrime57347 : Nat.Prime 57347 := by
  refine Erdos396Eighteen.check_prime 57347 2 16 [(2, 1), (53, 1), (541, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime53
    · exact isPrime541
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime181 : Nat.Prime 181 := by norm_num
private theorem isPrime8689 : Nat.Prime 8689 := by
  refine Erdos396Eighteen.check_prime 8689 13 14 [(2, 4), (3, 1), (181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime181
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime34757 : Nat.Prime 34757 := by
  refine Erdos396Eighteen.check_prime 34757 2 16 [(2, 2), (8689, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime8689
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime673 : Nat.Prime 673 := by norm_num
private theorem isPrime47111 : Nat.Prime 47111 := by
  refine Erdos396Eighteen.check_prime 47111 7 16 [(2, 1), (5, 1), (7, 1), (673, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime7
    · exact isPrime673
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime83 : Nat.Prime 83 := by norm_num
private theorem isPrime53453 : Nat.Prime 53453 := by
  refine Erdos396Eighteen.check_prime 53453 2 16 [(2, 2), (7, 1), (23, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime23
    · exact isPrime83
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime109 : Nat.Prime 109 := by norm_num
private theorem isPrime151 : Nat.Prime 151 := by norm_num
private theorem isPrime65837 : Nat.Prime 65837 := by
  refine Erdos396Eighteen.check_prime 65837 2 17 [(2, 2), (109, 1), (151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime109
    · exact isPrime151
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime359 : Nat.Prime 359 := by norm_num
private theorem isPrime33029 : Nat.Prime 33029 := by
  refine Erdos396Eighteen.check_prime 33029 2 16 [(2, 2), (23, 1), (359, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime359
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1583 : Nat.Prime 1583 := by norm_num
private theorem isPrime47491 : Nat.Prime 47491 := by
  refine Erdos396Eighteen.check_prime 47491 2 16 [(2, 1), (3, 1), (5, 1), (1583, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime1583
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime79 : Nat.Prime 79 := by norm_num
private theorem isPrime43609 : Nat.Prime 43609 := by
  refine Erdos396Eighteen.check_prime 43609 14 16 [(2, 3), (3, 1), (23, 1), (79, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime23
    · exact isPrime79
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime797 : Nat.Prime 797 := by norm_num
private theorem isPrime66949 : Nat.Prime 66949 := by
  refine Erdos396Eighteen.check_prime 66949 10 17 [(2, 2), (3, 1), (7, 1), (797, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime797
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime863 : Nat.Prime 863 := by norm_num
private theorem isPrime100109 : Nat.Prime 100109 := by
  refine Erdos396Eighteen.check_prime 100109 2 17 [(2, 2), (29, 1), (863, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime29
    · exact isPrime863
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime59 : Nat.Prime 59 := by norm_num
private theorem isPrime21713 : Nat.Prime 21713 := by
  refine Erdos396Eighteen.check_prime 21713 3 15 [(2, 4), (23, 1), (59, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime23
    · exact isPrime59
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime43427 : Nat.Prime 43427 := by
  refine Erdos396Eighteen.check_prime 43427 2 16 [(2, 1), (21713, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime21713
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime233 : Nat.Prime 233 := by norm_num
private theorem isPrime53591 : Nat.Prime 53591 := by
  refine Erdos396Eighteen.check_prime 53591 13 16 [(2, 1), (5, 1), (23, 1), (233, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime23
    · exact isPrime233
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime160967 : Nat.Prime 160967 := by
  refine Erdos396Eighteen.check_prime 160967 5 18 [(2, 1), (13, 1), (41, 1), (151, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime13
    · exact isPrime41
    · exact isPrime151
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime36541 : Nat.Prime 36541 := by
  refine Erdos396Eighteen.check_prime 36541 10 16 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime7
    · exact isPrime29
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime37 : Nat.Prime 37 := by norm_num
private theorem isPrime39887 : Nat.Prime 39887 := by
  refine Erdos396Eighteen.check_prime 39887 7 16 [(2, 1), (7, 2), (11, 1), (37, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime11
    · exact isPrime37
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime2767 : Nat.Prime 2767 := by norm_num
private theorem isPrime49807 : Nat.Prime 49807 := by
  refine Erdos396Eighteen.check_prime 49807 3 16 [(2, 1), (3, 2), (2767, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime2767
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

def largeW26Endpoints01 : List ℕ :=
  [465166079, 465492959, 466616027, 467133951, 467660543, 469497851, 469498334, 469729277, 478117311, 482322431, 486208511, 501480446, 501480447, 503031679, 503262143, 507477947, 515842046, 524270843, 525336431, 526049279, 532478843, 532658159, 534445919, 536321789]

theorem large_w26_excluded_01 {n W : ℕ} (wide : 26 ≤ W) (member : n ∈ largeW26Endpoints01) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW26Endpoints01, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime33637 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 465166079 % 33637 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime35353 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 465492959 % 35353 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67763 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 466616027 % 67763 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime33013 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 467133951 % 33013 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime31267 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 467660543 % 31267 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime99787 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 469497851 % 99787 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime47381 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 469498334 % 47381 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime57347 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 469729277 % 57347 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime34757 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 478117311 % 34757 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime47111 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 482322431 % 47111 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime53453 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 486208511 % 53453 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65837 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 501480446 % 65837 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime65837 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 501480447 % 65837 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime33029 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 503031679 % 33029 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime47491 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 503262143 % 47491 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime43609 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 507477947 % 43609 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime66949 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 515842046 % 66949 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime100109 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 524270843 % 100109 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime43427 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 525336431 % 43427 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime53591 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 526049279 % 53591 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime160967 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 532478843 % 160967 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime36541 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 532658159 % 36541 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime39887 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 534445919 % 39887 < 26) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime49807 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 536321789 % 49807 < 26) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w26_excluded_01
