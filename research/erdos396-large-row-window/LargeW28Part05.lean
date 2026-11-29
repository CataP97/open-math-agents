import LargeRowObstruction
import LucasCheck
import Mathlib.Tactic.NormNum.Prime

/-! Large-prime certificates for one group of width-28 residual endpoints. -/

namespace Erdos396FirstShell

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime457 : Nat.Prime 457 := by norm_num
private theorem isPrime116993 : Nat.Prime 116993 := by
  refine Erdos396Eighteen.check_prime 116993 3 17 [(2, 8), (457, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime457
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime577 : Nat.Prime 577 := by norm_num
private theorem isPrime79627 : Nat.Prime 79627 := by
  refine Erdos396Eighteen.check_prime 79627 3 17 [(2, 1), (3, 1), (23, 1), (577, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime23
    · exact isPrime577
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime109 : Nat.Prime 109 := by norm_num
private theorem isPrime199 : Nat.Prime 199 := by norm_num
private theorem isPrime130147 : Nat.Prime 130147 := by
  refine Erdos396Eighteen.check_prime 130147 14 17 [(2, 1), (3, 1), (109, 1), (199, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime109
    · exact isPrime199
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime6971 : Nat.Prime 6971 := by
  refine Erdos396Eighteen.check_prime 6971 2 13 [(2, 1), (5, 1), (17, 1), (41, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime17
    · exact isPrime41
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime264899 : Nat.Prime 264899 := by
  refine Erdos396Eighteen.check_prime 264899 2 19 [(2, 1), (19, 1), (6971, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime19
    · exact isPrime6971
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime97 : Nat.Prime 97 := by norm_num
private theorem isPrime85361 : Nat.Prime 85361 := by
  refine Erdos396Eighteen.check_prime 85361 3 17 [(2, 4), (5, 1), (11, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime11
    · exact isPrime97
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime827 : Nat.Prime 827 := by norm_num
private theorem isPrime66161 : Nat.Prime 66161 := by
  refine Erdos396Eighteen.check_prime 66161 3 17 [(2, 4), (5, 1), (827, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime827
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime131 : Nat.Prime 131 := by norm_num
private theorem isPrime157 : Nat.Prime 157 := by norm_num
private theorem isPrime287939 : Nat.Prime 287939 := by
  refine Erdos396Eighteen.check_prime 287939 2 19 [(2, 1), (7, 1), (131, 1), (157, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime7
    · exact isPrime131
    · exact isPrime157
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1877 : Nat.Prime 1877 := by norm_num
private theorem isPrime93851 : Nat.Prime 93851 := by
  refine Erdos396Eighteen.check_prime 93851 2 17 [(2, 1), (5, 2), (1877, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1877
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime69313 : Nat.Prime 69313 := by
  refine Erdos396Eighteen.check_prime 69313 10 17 [(2, 6), (3, 1), (19, 2)]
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

private theorem isPrime198851 : Nat.Prime 198851 := by
  refine Erdos396Eighteen.check_prime 198851 2 18 [(2, 1), (5, 2), (41, 1), (97, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime41
    · exact isPrime97
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime193 : Nat.Prime 193 := by norm_num
private theorem isPrime69481 : Nat.Prime 69481 := by
  refine Erdos396Eighteen.check_prime 69481 7 17 [(2, 3), (3, 2), (5, 1), (193, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime193
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime47 : Nat.Prime 47 := by norm_num
private theorem isPrime173713 : Nat.Prime 173713 := by
  refine Erdos396Eighteen.check_prime 173713 5 18 [(2, 4), (3, 1), (7, 1), (11, 1), (47, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime11
    · exact isPrime47
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1597 : Nat.Prime 1597 := by norm_num
private theorem isPrime86239 : Nat.Prime 86239 := by
  refine Erdos396Eighteen.check_prime 86239 3 17 [(2, 1), (3, 3), (1597, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime1597
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime6679 : Nat.Prime 6679 := by
  refine Erdos396Eighteen.check_prime 6679 7 13 [(2, 1), (3, 2), (7, 1), (53, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime53
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime66791 : Nat.Prime 66791 := by
  refine Erdos396Eighteen.check_prime 66791 7 17 [(2, 1), (5, 1), (6679, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime6679
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime541 : Nat.Prime 541 := by norm_num
private theorem isPrime71413 : Nat.Prime 71413 := by
  refine Erdos396Eighteen.check_prime 71413 2 17 [(2, 2), (3, 1), (11, 1), (541, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11
    · exact isPrime541
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime181 : Nat.Prime 181 := by norm_num
private theorem isPrime72763 : Nat.Prime 72763 := by
  refine Erdos396Eighteen.check_prime 72763 2 17 [(2, 1), (3, 1), (67, 1), (181, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime67
    · exact isPrime181
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime83 : Nat.Prime 83 := by norm_num
private theorem isPrime67231 : Nat.Prime 67231 := by
  refine Erdos396Eighteen.check_prime 67231 3 17 [(2, 1), (3, 4), (5, 1), (83, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime5
    · exact isPrime83
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime907 : Nat.Prime 907 := by norm_num
private theorem isPrime103399 : Nat.Prime 103399 := by
  refine Erdos396Eighteen.check_prime 103399 3 17 [(2, 1), (3, 1), (19, 1), (907, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime19
    · exact isPrime907
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime1451 : Nat.Prime 1451 := by norm_num
private theorem isPrime72551 : Nat.Prime 72551 := by
  refine Erdos396Eighteen.check_prime 72551 13 17 [(2, 1), (5, 2), (1451, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime1451
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime283 : Nat.Prime 283 := by norm_num
private theorem isPrime11321 : Nat.Prime 11321 := by
  refine Erdos396Eighteen.check_prime 11321 3 14 [(2, 3), (5, 1), (283, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime5
    · exact isPrime283
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime67927 : Nat.Prime 67927 := by
  refine Erdos396Eighteen.check_prime 67927 3 17 [(2, 1), (3, 1), (11321, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime11321
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime71527 : Nat.Prime 71527 := by
  refine Erdos396Eighteen.check_prime 71527 3 17 [(2, 1), (3, 1), (7, 1), (13, 1), (131, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime3
    · exact isPrime7
    · exact isPrime13
    · exact isPrime131
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime691 : Nat.Prime 691 := by norm_num
private theorem isPrime35933 : Nat.Prime 35933 := by
  refine Erdos396Eighteen.check_prime 35933 2 16 [(2, 2), (13, 1), (691, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact isPrime2
    · exact isPrime13
    · exact isPrime691
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals decide +kernel

private theorem isPrime71867 : Nat.Prime 71867 := by
  refine Erdos396Eighteen.check_prime 71867 2 17 [(2, 1), (35933, 1)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact isPrime2
    · exact isPrime35933
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel

def largeW28Endpoints05 : List ℕ :=
  [2105523039, 2108682223, 2112806399, 2117072831, 2121989118, 2122312574, 2130460670, 2133327103, 2133523455, 2136455165, 2136471293, 2136471295, 2136669919, 2136829949, 2137378815, 2137391102, 2137849727, 2138013053, 2138808319, 2139021149, 2139021245, 2139021246, 2139086463, 2140846079]

theorem large_w28_excluded_05 {n W : ℕ} (wide : 28 ≤ W) (member : n ∈ largeW28Endpoints05) :
    ¬ n.descFactorial W ∣ n.centralBinom := by
  simp only [largeW28Endpoints05, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact large_prime_window_obstruction isPrime116993 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2105523039 % 116993 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime79627 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2108682223 % 79627 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime130147 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2112806399 % 130147 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime264899 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2117072831 % 264899 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime85361 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2121989118 % 85361 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime66161 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2122312574 % 66161 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime287939 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2130460670 % 287939 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime93851 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2133327103 % 93851 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime69313 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2133523455 % 69313 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime198851 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2136455165 % 198851 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime69481 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2136471293 % 69481 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime69481 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2136471295 % 69481 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime173713 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2136669919 % 173713 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime86239 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2136829949 % 86239 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime66791 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2137378815 % 66791 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71413 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2137391102 % 71413 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime72763 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2137849727 % 72763 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67231 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2138013053 % 67231 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime103399 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2138808319 % 103399 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime72551 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2139021149 % 72551 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67927 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2139021245 % 67927 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime67927 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2139021246 % 67927 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71527 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2139086463 % 71527 < 28) wide) (by decide +kernel)
  · exact large_prime_window_obstruction isPrime71867 (by decide +kernel)
      (lt_of_lt_of_le (by decide +kernel : 2140846079 % 71867 < 28) wide) (by decide +kernel)

end Erdos396FirstShell

#print axioms Erdos396FirstShell.large_w28_excluded_05
